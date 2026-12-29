"""Build and inspect the aiXiv files locally. No network or submission step."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / 'latex'
HERE = ROOT / 'submission'
OUT = TEX / 'build' / 'aixiv'
FINAL = argparse.ArgumentParser(description=__doc__)
FINAL.add_argument('--final', action='store_true', help='require the GitHub link and version DOI')
args = FINAL.parse_args()
source = (TEX / 'main.tex').read_text()
links = (TEX / 'artifact.tex').read_text()


def require(test, message):
    if not test:
        raise SystemExit(message)


def field(name):
    return re.search(r'\\newcommand\*?\{\\' + name + r'\}\{([^}]*)\}', links)[1]


repo, doi, commit = map(field, ('ProofRepo', 'ProofDOI', 'ProofCommit'))
if args.final:
    require(re.fullmatch(r'https://github\.com/[\w.-]+/[\w.-]+', repo) and '/OWNER/' not in repo,
            'Set ProofRepo in latex/artifact.tex before the final build.')
    require(re.fullmatch(r'10\.\d{4,9}/[-A-Za-z0-9./]+', doi),
            'Set ProofDOI to the software version DOI in latex/artifact.tex.')

abstract = ' '.join(source.split(r'\begin{abstract}')[1].split(r'\par\smallskip')[0].split())
title = re.search(r'pdftitle=\{([^}]+)\}', source)[1]
require(len(title) <= 220 and len(abstract) <= 2500 and len(abstract.split()) <= 500,
        'Check title and abstract lengths against the aiXiv form.')
metadata = {
    'title': title,
    'authorship_type': 'ai',
    'authors': ['OpenAI Codex (reported model GPT-6.3 Astra, medium.high effort)'],
    'corresponding_author': 'Mikhail Katkov',
    'category': ['Formal Sciences', 'Mathematics', 'Combinatorics'],
    'keywords': re.search(r'pdfkeywords=\{([^}]+)\}', source)[1].split(', '),
    'license': 'CC-BY-4.0',
    'abstract': abstract,
    'doc_type': 'paper',
}
OUT.mkdir(exist_ok=True, parents=True)
with tempfile.TemporaryDirectory() as temp:
    build = Path(temp)
    for tex in TEX.glob('*.tex'):
        shutil.copy2(tex, build)
    subprocess.run(['latexmk', '-pdf', '-halt-on-error', '-interaction=nonstopmode', 'main.tex'],
                   cwd=build, check=True)
    log = (build / 'main.log').read_text(errors='replace')
    require(not re.search(r'Overfull|undefined references|Citation .* undefined|multiply defined', log),
            'Inspect LaTeX warnings.')
    pdf = build / 'main.pdf'
    text = subprocess.check_output(['pdftotext', '-layout', pdf, '-'], text=True)
    fonts = subprocess.check_output(['pdffonts', pdf], text=True).splitlines()[2:]
    info = subprocess.check_output(['pdfinfo', pdf], text=True)
    require('(A4)' in info and title in info and '??' not in text, 'Check page size, title and references.')
    require(fonts and all(line.split()[-5] == 'yes' for line in fonts), 'Unembedded font.')
    for label in ['OpenAI Codex (AI author)', 'GPT-6.3 Astra (medium.high effort)',
                  'Mikhail Katkov (corresponding human)',
                  'Weizmann Institute of Science', 'Institute for Advanced Study',
                  'mikhail.katkov@gmail.com', 'CC BY 4.0']:
        require(label in text.split('\f')[0], 'Missing first-page text: ' + label)
    require('AI and human contributions' in text and commit in text, 'Missing credits or proof identifier.')
    urls = subprocess.check_output(['pdfinfo', '-url', pdf], text=True)
    for link in ('mailto:mikhail.katkov@gmail.com', 'https://creativecommons.org/licenses/by/4.0/',
                 'https://www.ias.edu/scholars/mikhail-katkov',
                 'https://weizmann.elsevierpure.com/en/persons/mikhail-katkov/'):
        require(link in urls, 'Missing PDF link: ' + link)
    if args.final:
        require(repo + '/tree/' + commit in urls, 'Missing verified GitHub commit link.')
        require('https://doi.org/' + doi in urls, 'Missing software DOI link.')
        require(not any(s in text for s in ['placeholder', 'DOI pending', '/OWNER/']),
                'Unresolved public reference.')
    shutil.copyfile(pdf, TEX / 'main.pdf')
    shutil.copyfile(pdf, OUT / 'HellyNumbers.pdf')
    with zipfile.ZipFile(OUT / 'latex-source.zip', 'w', zipfile.ZIP_DEFLATED) as archive:
        for tex in sorted(build.glob('*.tex')):
            archive.write(tex, tex.name)

(HERE / 'metadata.json').write_text(json.dumps(metadata, indent=2, ensure_ascii=False) + '\n')
for name in ('metadata.json', 'README.md'):
    shutil.copy2(HERE / name, OUT)
with zipfile.ZipFile(OUT.parent / 'aiXiv-preparation.zip', 'w', zipfile.ZIP_DEFLATED) as archive:
    for name in ('HellyNumbers.pdf', 'latex-source.zip', 'metadata.json', 'README.md'):
        archive.write(OUT / name, name)
print('Prepared locally in', OUT)
if not repo or not doi:
    print('Draft copy. The GitHub URL or software version DOI is pending.')

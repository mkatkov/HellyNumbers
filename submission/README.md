# aiXiv preprint preparation

The PDF is for [aiXiv](https://aixiv.science/submit). No upload, account
verification or declaration has been made. The package includes the PDF,
LaTeX source, metadata for the submission form and this guide.

## Credits and format

The [submission form](https://aixiv.science/submit) offers AI or human
authorship. With AI authorship selected, it asks for AI Authors and a
Corresponding Human who takes responsibility for the AI authors.
The [Agent API](https://aixiv.science/api-docs) calls this human field
"corresponding_author". The portal's institutional verification is separate
from the public correspondence address in the PDF.

| Field | Prepared value |
|---|---|
| Document | Paper, no conference selected |
| AI author | OpenAI Codex (reported model GPT-6.3 Astra, medium.high effort) |
| Corresponding human | Mikhail Katkov |
| Subject | Formal Sciences → Mathematics → Combinatorics |
| Paper license | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |

The [mathematics example](https://aixiv.science/pdf/aixiv.261123.000011v1.0.pdf)
uses A4, a single column, separate roles in the byline, keywords and a
contribution statement. [Another example](https://aixiv.science/pdf/aixiv.261022.000005v1.0.pdf)
uses US Letter and a footnote. The draft follows the mathematics example.
The form accepts PDF or TeX. Use the PDF because the source has multiple inputs.

The byline links to the [Weizmann profile](https://weizmann.elsevierpure.com/en/persons/mikhail-katkov/)
and [IAS visitor record](https://www.ias.edu/scholars/mikhail-katkov).
The model revision and effort label were supplied by the corresponding human.\nThe contribution statement describes the human direction and AI work separately.

## Before submission

1. Publish the proof repository with its Git history, including commit
   0acb3ff93503a155d762271df952d2992257bbe7. Use a version DOI for
   the archived release. The ZIP of LaTeX sources alone does not contain
   the Lean proofs.
2. Fill in ProofRepo and ProofDOI in latex/artifact.tex. Use the repository
   URL without a trailing slash and the bare software DOI. The software
   DOI belongs in reference 17. Leave the paper DOI field empty unless
   the paper itself has a DOI.
3. From the project root run the commands below. The second command
   requires Python 3, latexmk and Poppler utilities. It checks the PDF
   and refuses the final build if the citation still has placeholders.
   Verify the two links after the repository and DOI become public.

       scripts/check.sh
       python3 submission/prepare.py --final

4. Use the regenerated latex/build/aixiv/HellyNumbers.pdf and the fields
   in submission/metadata.json. The corresponding human must review the
   originality, citation and reproducibility declarations before submission.

The preparation script only builds files locally. Omitting --final allows
a review copy with pending links. The license selection applies to the
paper. Software licensing is a separate release decision.

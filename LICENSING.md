# Licensing and attribution

| Material | Terms |
| --- | --- |
| Original Lean and Python source in `proof/formal/`, including generated Lean source, and `proof/crosscheck.py` | [Apache License 2.0](LICENSE) |
| Original Python source in `proof/output/submission/verification/` and `scripts/` | [Apache License 2.0](LICENSE) |
| Upstream source and associated files in `proof/vendor/oai/lean/` | The [upstream Apache License 2.0](proof/vendor/oai/lean/LICENSE) and original notices apply. |
| Manuscript PDF and TeX, narrative documentation, separate datasets including `bands.jsonl`, and recorded logs | No additional public licence is granted for these materials. They are outside the project code licence. |

These grants cover rights held by the contributors in their own code. Existing third-party notices and terms remain in effect. The root `LICENSE` contains the terms for the original code specified above. Software downloaded by the build, including Lean and Mathlib, retains its own licence.

## Upstream source

The formalization imports a subset of [OpenAI’s mathematics development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), in particular the cyclic height machinery in the Beal development. The snapshot contains the required 798 OAI modules and associated build metadata. The files are unmodified. Their SHA-256 digests are listed in [formal/oai.sha256](proof/formal/oai.sha256).

The local module [Hickerson.External](proof/formal/upstream/Hickerson/External.lean) constructs the height input from the imported theorems. The project modules in `proof/formal/upstream/Hickerson/` are part of this formalization. The external sources are in `proof/vendor/`.

## Scholarly credit

For discussion of the mathematics, cite the paper named in the [project overview](README.md) and the specific revision of the formalization examined. Cite the upstream work directly when relying on its results. This is a request for scholarly attribution, separate from the legal conditions in the code licence.

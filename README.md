# Sharp size and weight bounds for a two-port permanent matrix

For prescribed distinct port indices in order $n$, the six permanent conditions in [Valiant's paper, p. 196](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf#page=8) are feasible exactly when $n\ge 4$ and the common transfer is a nonzero even integer. For each such transfer the minimum number of nonzero positions is $n+6$. At order four a single matrix attains both minimum support and the least number of entries larger than one in absolute value. The latter minimum is zero for transfer ±2 and two for every other feasible transfer.

## What the statements say

- `PortGlobal.classification` determines the parameters for existence and the exact least support in every order. It supplies a witness separately for each feasible pair of ports and each transfer.
- `PortFour.classification` determines feasibility and proves both minima with a single witness for each prescribed ordered pair of ports and transfer.

The [statement](Challenge.lean) defines permanents, the two-port conditions and the entry counts. [Solution](Solution.lean) imports the proof tree. The [root configuration](comparator.json) lists the two checked statements. See the [article](Proof.md) for a matching-based proof and the construction. The equality classification, counts, fixed-arc variant and directed interpretations in the article lie outside these two comparison targets.

All integer positions may vary. The [earlier example by akiezun](https://github.com/facebookresearch/atlas-lean/blob/b96b4e4dad0aacb90dcae7db48fa199d0cb3ebb2/CSLibExt/Complexity/KeyTheorems/PermanentSharpPComplete/Gadgets/Xor.lean#L25-L55) already gives transfer two. The order bound is stated by Valiant. The comparison treats the universal optimization problem. Neither priority nor an error in the counting reduction is claimed.

## Formal route

[PortPeel](PortPeel.lean) removes forced entries from retained minors. [PortSeven](PortSeven.lean) gives the degree reduction. [PortFive](PortFive.lean) excludes the remaining five-index obstruction, and [PortSmall](PortSmall.lean) closes the small orders. [PortParity](PortParity.lean) proves the parity condition by integer expansions. [PortGlobal](PortGlobal.lean) embeds the four-index construction with additional isolated unit entries. [PortFour](PortFour.lean) handles arbitrary port labels in order four.

## Reproduction

Use the pinned [Lean 4.37.1 toolchain](lean-toolchain), including Lake, with Python 3.11 or newer. The [manifest](lake-manifest.json) has no external packages. Start in a clean checkout with the selected toolchain already installed.

```sh
python -I -B tools/rebuild.py
```

This checks the [file hashes](SHA256SUMS), builds the proof modules in order, builds the separate comparison specification, runs the default Lake build, and checks the axiom lists against [the recorded output](evidence/axioms.txt). The only two incomplete proofs are the required theorem stubs in the comparison specification. No proof module imports that file. The permitted dependencies are `propext`, `Quot.sound` and `Classical.choice`.

Separate local checks are recorded in [checks.json](evidence/checks.json). The [kernel replay](evidence/leanchecker.out), [type and dependency check](evidence/lakepure.out) and [verified con-ron comparison](evidence/compare-path-redacted.txt) succeeded. The comparison transcript replaces one local filesystem path with the exported filename. The hashes in the JSON refer to the original outputs. Machine-specific compiled files may vary. The rebuild command checks the Lean build and axiom reports only. It does not install or run the additional external checkers.

## Research assistance

OpenAI Codex (GPT-6) with native subagents performed the mathematical derivations, source search, Lean development, expository drafting and adversarial checks. No human verification of the mathematics, peer review or endorsement by the cited authors is claimed.

# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper and for its
  publication.
- Formalization: Claude Code in the VS Code extension, version 2.1.354 for the first formalization and
  2.1.358 for the revision of the descriptions, one session each, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main sessions and the sub-agents.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.2.
- Review: no person has reviewed the proofs. Sub-agents independent of the writer (Claude Opus 5.6)
  checked the statements, the proofs and the report against the LaTeX source of the paper, and the
  report's account of the literature against the sources.

## First formalization (2026-12-23)

How it was made:

- The main session read the LaTeX source and the figures, wrote the inventory of the claims, the
  definitions and the statements, and proved them. It read the weights of the links in Figs. 1 and 2
  from the vector drawing.
- It tested the claims by computation before proving them: the values of the figures, the optimal
  partitions by branch and bound, the decodings of the message of Fig. 1, and networks of separate links.
- An independent sub-agent checked the statements against the paper and its figures. It asked for examples
  where the extensions of the search algorithm improve its result, and found that the length within modules
  is not monotone, and that a Huffman codeword in a module can be longer than in the global code.
- A second sub-agent checked the statements and the proofs. It asked for the counterexample on the paper's
  own sample network, for an example with the submodules that the algorithm finds, and for corrections of
  docstrings. The main session applied them.
- A third sub-agent checked the report against the paper, the Lean code and the literature. It found a claim
  of the paper that the report had missed, on lists of distant locations, a condition left out of the
  account of the trapped surfer, a theorem left out of the dependency table, and errors in the account of
  earlier work. The main session proved the counterexample and corrected the report. The sub-agent checked
  the result, and asked for corrections of wording, which the main session made.
- The main session ran the audit of the axioms, the route check and Comparator, and wrote the documents.

Figures, from the start, 2026-12-23 09:01 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
2026-12-23 10:57 (UTC−08:00), from the session transcript:

- elapsed time: 1.94 h;
- sub-agents: 4, at most 2 running at once, one of them resumed once, 0.4 h of work in all. One of the four
  was not finished at that time, and did not work on this repository;
- sub-agents: 142 tool calls; tokens: 0.16M output, 1.06M input, 10M cache reads;
- main session: 379 tool calls; tokens: 0.70M output, 1.98M input, 65M cache reads;
- model calls: `claude-opus-5-6`, 283 by the main session and 61 by the sub-agents.

## Revision of the descriptions (2026-12-26)

The maintainer asked for corrections of the descriptions, from a review of the metadata, the README, the
report and the docstrings. No definition, statement or proof changed.

How it was made:

- The main session compared each point of the review with the Lean statements, and read the coordinates of the
  curves of Fig. 2 from the vector drawing.
- It corrected the metadata, the README, the report and the docstrings of the Challenge, the Solution and the
  library: the map equation as a lower bound for binary codes, the almost sure convergence of the visit
  frequencies, what is proved and what is observed on the length within modules in Fig. 2, the hypotheses on
  undirected networks, the reading of the modularity as probabilities, and the codewords of unused labels.
- It ran the build, the audit of the axioms, the route check, the checks of the documents and Comparator.

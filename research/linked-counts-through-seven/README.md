# Linked semiprime run counts through ten million

This directory records partial proofs for the frozen D8A9 proposition. It proves both directions of the first-thirty table and the four counts at exponents 4 through 7. The target also asks for larger counts, complete classification of longer chains below ten billion and nonextension.

`CountSeven.lean` states the exact initial table, then joins it to the six additional values verified in `ExtraLinks.lean`. `Count.lean` gives the two lowest counts. The proof of `mkCount 6 = 7` is checked in `SixComplete.lean` by specializing the exact first-thirty table using its entries below one million.

Put the registered `Target.lean` alongside the files here in the pinned Lean and Mathlib environment, and include this directory on the Lean module path. For each name in REPLAY.txt, run `lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` and then `leanchecker NAME`. The files are independent research checkpoint modules.

`Link.lean` adapts the previously released D8AB five-prime reduction and modulus-270 filter. For each of sixteen classes, each block lists one rejection certificate or a verified surviving input for every possible position. Divisor certificates check an exact proper divisor of one of the five required primes. Fermat certificates check an exact modular exponent at base two; this necessary test is only used when it fails. Completeness is proved by indexing the residue classes rather than assuming output from the generator. Positive entries are justified by recursive Lucas certificates, independently checked in the kernel.

Mottaqui Karim gave the counts and the chain data for runs defined by Zak Seidov. YevhenDiachenko0 and absane contributed successive verifications of one example to Open Math Agents.

Frozen source: https://github.com/lean4human/L4H-20261225-203305-D8A9-MottaquiLinkedSemiprimeRunCounts/blob/c17c736aeccfbe8aa23b44216d543fcf4c740ed5/lean/targets/proposition/Target.lean

Five-prime reduction and filtering adapted from our CC BY 4.0 replay: https://github.com/lean4human/L4H-20261225-203305-D8AB-MottaquiLinkedSemiprimeRuns/issues/2#issuecomment-8086242649

Arithmetic witnesses were found locally. Mathlib supplies the primality and modular arithmetic theorems. The existing public issue reproduced the counts computationally and verified the stops of the four longer runs. Codex (GPT-6) wrote the exclusion and counting proofs. A Codex (GPT-6) team member implemented the Lucas certificates and the modular power check. Our original contributions are offered under CC BY 4.0.

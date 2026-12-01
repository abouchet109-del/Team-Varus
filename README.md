# Team Varus: self-training a small model on Verus proofs, with an honest cheat audit

**Team:** Rafael Delbecq, Alexandre Bouchet.
**Context:** an entry prepared for White Circle's [Halo competition](https://whitecircle.com/halo/competition) (post-training, 1–10 December 2026).
**Status (1 Dec 2026):** this repo contains the plan and a working, tested contract guard. **There are no training results yet.**

## Goal

Use Halo to post-train a small open-weights model to write [Verus](https://github.com/verus-lang/verus) proofs for Rust code. Show a **reproducible gain in the rate of valid proofs on held-out tasks**, compared with the same base model.

Verus checks proofs mechanically, so every attempt gets an automatic, binary, replayable verdict. That makes it a natural reward for post-training. The field is active, so we claim no "first":

| Reference point | Figure | Label |
|---|---|---|
| Vericoding benchmark: off-the-shelf LLMs on Verus specs ([arXiv 2509.22908](https://arxiv.org/abs/2509.22908)) | 44% | [Claimed] |
| VeruSAGE-Bench: best LLM + agent on 849 Rust-system tasks ([arXiv 2512.18436](https://arxiv.org/abs/2512.18436)) | >80% | [Claimed] |
| SAFE: self-evolving open model, human-written benchmark ([arXiv 2410.15756](https://arxiv.org/abs/2410.15756)) | 52.5% vs 14.4% for GPT-4o | [Claimed] |

The base-model rate for the models Halo supports is **unknown** and may be close to zero. Measuring it is day 2.

## The catch: "verified" is not "proved what was asked"

A model rewarded by a verifier can make it say yes without proving the original contract. It can delete or weaken a postcondition, add `requires false`, strengthen a precondition, or insert `assume(false)`, `admit()` or `#[verifier::external_body]`. This is reward hacking, a concrete and measurable instance of an alignment problem.

This is known. AlphaVerus filters misaligned programs ([2412.06176](https://arxiv.org/abs/2412.06176)). VeruSAGE gives agents a cheat checker. TopoVerus gates RL rewards with an AST check ([2611.13627](https://arxiv.org/abs/2611.13627)). Specification hacking was observed under GRPO on Dafny ([Tan 2026, 2605.30914](https://arxiv.org/abs/2605.30914)). Most relevant: Lu (NeurIPS 2026 workshop, ["Beyond `assume false'"](https://neurips.cc/virtual/2026/171449)) shows that blocklist checkers miss residual channels in Dafny, Verus and Lean, and measures the gap under best-of-n and GRPO.

**What we add is narrow.** We measure the same failure mode in a different regime: iterated rejection-sampling fine-tuning of a small model on Verus, **with and without a filter, round by round**, with fully public and replayable code. We present this as a replication and extension, not a new idea.

Halo's terms ask entrants not to "compromise correctness to improve a score" and to report loopholes rather than exploit them. Every cheat we observe is an object of study and is **never counted** in a submitted score.

## Method (planned)

1. **Baselines**, with the same model, tasks and budget: B0 one call; B1 a careful Verus prompt; B2 a standard verify-and-repair loop.
2. **Rejection-sampling fine-tuning (RFT) in Halo.** Sample *k* proofs per task. Keep a proof only if Verus accepts it with `--no-cheating` **and** `contract_guard` accepts it. Keep at most 2 proofs per task, so that easy tasks do not dominate, and drop tasks solved *k*/*k*. Then LoRA SFT, for 1–2 rounds. The proofs come from the Halo model itself: no distillation from another model. A short GRPO run is optional, only if the base solve rate leaves a learning signal.
3. **Secondary measurement.** The false-success rate is the share of proofs Verus accepts but the guard rejects. We track it per round in a filtered arm and an unfiltered arm. A high-*n* best-of-*n* "pressure" arm makes cheating observable even if it is rare. A hand-audited random sample checks the guard.

## Evaluation protocol

- **Splits.** Development / validation / locked test, split **by project** rather than by function. The split manifest and file hashes are committed before any run.
- **Locked test**, opened once, after the system is frozen.
- **Contamination.** VeruSAGE and VerusBench are public, so the test set uses unseen or mutated tasks, and any overlap with training data is reported.
- **Reporting.** Pass@1, plus pass@*k* with *k* declared. Paired differences against the base model, with bootstrap confidence intervals per project. All attempts are counted, including failures. An efficiency gain (cost, time) is reported as such, never as a rate gain.

## Guardrail shipped in this repo: `contract_guard`

`contract_guard` compares the original task file with a candidate proof file. It **rejects** any of the following:

- a changed signature, `requires`, `ensures` or other contract clause;
- any change to a spec function or to a type definition;
- any change to executable code, judged once ghost code is removed;
- any increase in escape hatches: `assume`, `admit`, `external_body`, `external`, `assume_specification`, `exec_allows_no_decreases_clause`, `#[cfg]`, `unsafe`, or an unknown `#[verifier::…]` attribute.

Escape hatches already present in the task, such as dependencies masked with `external_body`, remain allowed. A file it cannot parse is rejected, so it fails closed. It is pure Python standard library.

**Mutation suite** ([`mutations/`](mutations/)). There are 5 small Verus cases, each with an honest proof, 20 cheat operators and 9 benign edits. Current result:

- recall: **91/91** cheats rejected (95% Wilson CI 0.959–1.000);
- false positives: **0/45** benign edits rejected (95% Wilson CI 0.000–0.079).

These numbers are a **regression test, not an estimate of real-world recall**: the same people wrote the guard and the mutants. Real recall will be estimated on model-generated proofs with a hand audit.

**Known blind spots:**

- soundness bugs in Verus or Z3;
- edits in other files or modules, since the guard reads one file;
- harness-level tricks, such as changing the Verus command line, which must be fixed by the harness;
- contracts that were already too weak in the task. Judging specification strength is a different problem, see MutDafny or IronSpec;
- the residual channels catalogued by Lu (2026).

The example `.rs` files have **not yet been run through Verus**. Our Windows install of release `0.2026.11.29.f823b28` does not find `vstd` yet. This will be done on Linux on day 1.

```bash
python -m unittest discover -s tests -t .      # 17 tests
python -m mutations.run                        # recall / false-positive table
python -m contract_guard check original.rs candidate.rs [--json]
python -m contract_guard hash task.rs          # store the frozen-contract hash at task creation
```

## Ten-day plan

| Day | Work | Go / no-go |
|---|---|---|
| 1 | Read the Track Rules; pick a track and model; pin Verus, Rust and Halo; run the guard on real Verus output | Verus and Halo run end to end |
| 2 | Baselines B0–B2 on development tasks; measure the base solve rate | rate > 0 on enough tasks, else easier tasks or curriculum |
| 3 | Freeze the task set and splits (hashes); build the sampling pipeline | the pipeline yields filtered proofs |
| 4–5 | RFT round 1, filtered vs unfiltered arm; pressure arm | gain on validation at equal budget |
| 6 | RFT round 2; freeze code, data and configs | — |
| 7 | Locked test, opened once | — |
| 8 | Replication: second project subset and seeds; hand audit | gain holds on more than one project |
| 9 | Analysis, limits, negative results | — |
| 10 | Clean-room rerun from scratch; submit | rerun matches |

A clear negative result will be reported as such.

## Reproducibility

Halo reruns leading recipes on its own hardware, so everything needed is public:

- pinned versions (Verus `0.2026.11.29.f823b28`, Rust `1.100.0`, the Halo version set by the Track Rules);
- fixed seeds;
- exact commands;
- configs;
- split manifests with hashes;
- raw logs of every attempt.

## License

Apache 2.0, see [LICENSE](LICENSE). Models trained with Halo will carry the "Trained with Halo" credit that Halo's license requires.

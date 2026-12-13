# Numerical premises and witness scope

The labels E1–E5 below refer to the **mathematical premises** in manuscript §3. The editorial correction called E1 is the frozen manuscript revision.

| Premise | Recorded data and check |
| --- | --- |
| E1 · Scalar root | P1 `endpoints`, `step_records` and `cell_tubes_exact` bind the strict endpoint signs and positive clock to the scalar bracket for the three 1,024-cell runs. The Taylor log records `initial`, `tube`, `picard`, `clock`, `c`, `remainder` and `end`. |
| E2 · Reference tube | P2 exact `q_range` and `bounds` tie each cell to P1 and test the stored clock, derivative and Hessian inequalities and their aggregate. Derived inequalities are conditional on the enclosure generation. |
| E3 · Signed central derivative and metric | P3 `all_steps`, `q_src`, `J_unsigned_exact`, `K` and `DS0_exact` bind the 7 state and 49 matrix components and one application of the twist. The original rational (G), LDL and Loewner checks, R1 conversion and exact central contraction bound use the original metric. |
| E4 · Domain transport | v5/t4/t7/t8 bind `R`, `H0`, `r`, `P`, `w`, clock and transformed derivative boxes to the recorded transport and contraction bounds. The refined domains add recorded centre and backward barriers. A legacy R3 fragment binds inherited v5. These checks use stored enclosures. |
| E5 · Quadratic predictor residual | R2-v9 and R3-x4 record the same seven signed intervals. Their intersection with R3B `b_raw`, the interval derivative `A`, predictor `v/u`, residual boxes and one uniform `Q_second` record for each selected cover bind the rational residual gates. This is a signed interval argument over each ([-H,H]). |

A uses record 0 with v5/t8. B uses record 10 with t4/t4. B′ uses record 11 with t7/t7. Each record links its predictor existence domain, true-centred attraction domain, rational radius, contraction and exact square to `claims.json`. The finite checks do not determine an optimal radius or stability boundary. A0 is inherited.

The derivation uses the true fixed point for the attraction ball, the original (G), and the square of the half-return on the applicable invariant domain. The base system is the three-node reduced section with no self-coupling. A physical time rate, global basin, stability in a larger model and scientific priority remain unresolved. The original coefficient generation, TPS/Jet/Arb computation, enclosure generation and source provenance stay within the stated assumptions. The prior review's F-05 qualifies the enclosures and ED-01 concerns an erroneous decimal multiplier in the historical A1 text. In A, the exact difference between the t8 domain radius and the certified radius is (10^{-12}).

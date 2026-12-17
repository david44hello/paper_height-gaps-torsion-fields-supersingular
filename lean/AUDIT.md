# Kernel axiom audit

Lean reported dependencies for 10 distinct declarations in 10 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 24.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HeightGaps.sec3_2_eq6` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec3_3_eq7` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec4_3_amplification` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec6_2_invertible` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec6_3_nonunit` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec7_4_eq14` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec7_eq14_multiplicative` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec8_1_eq1` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec8_1_eq2` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeightGaps.sec8_1_eq2_weil` | 34 | `Classical.choice`, `Quot.sound`, `propext` |

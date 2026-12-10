# palomar-proofs

Standalone Lean 4 (`v4.35.0-rc2`) formalizations prepared for submission to the Palomar Registry.
All **56 subprojects** cover **64 pure-blank `FormalConjectures` theorems** (zero `sorry`, zero `exact?`, zero upstream open/merged PR collisions at packaging time), with same-file theorems bundled cleanly where applicable.

## How Collaborators Submit Different Directories
1. Ensure your GitHub account has push access (Collaborator `Write`, or your own fork).
2. On `https://submit.palomar-registry.org`, enter the full 40-char `Commit` SHA and explicitly select:
   - **Project directory**: `<dir_name>` (e.g. `green_32`)
   - **Comparator configuration**: `<dir_name>/comparator.json` (e.g. `green_32/comparator.json`)
3. Select the truthful authorization relationship (`I am a responsible author or maintainer of it` for `znhjsnb`, or `I have approval from a responsible author or maintainer` for authorized collaborators).

## Multi-Theorem Bundles (6 Directories -> 14 Theorems)
- `green_32`: `Green32.green_32.variants.finite_field`, `Green32.green_32.variants.sh20_general`
- `erdos_750`: `Erdos750.erdos_750.variants.c_gt_quarter`, `Erdos750.erdos_750.variants.epsilon`
- `erdos_1128`: `Erdos1128.erdos_1128.prikryMills`, `Erdos1128.erdos_1128.variants.prikryMills_explicit`
- `erdos_283`: `Erdos283.erdos_283.variants.burr`, `Erdos283.erdos_283.variants.van_doorn_linear`
- `erdos_1100`: `Erdos1100.erdos_1100.variants.erdos_tenenbaum_g`, `Erdos1100.erdos_1100.variants.erdos_hall`, `Erdos1100.erdos_1100.variants.erdos_tenenbaum_max`
- `erdos_1048`: `Erdos1048.erdos_1048.variants.r_le_one`, `Erdos1048.erdos_1048.variants.diam_gt_two_sub_sq`, `Erdos1048.erdos_1048.variants.diam_gt_inv_r`

## Single-Theorem Subprojects (50 Directories -> 50 Theorems)
- Existing Wave-1/2 (15): `erdos_214`, `erdos_214_egmrss`, `erdos_418`, `erdos_579`, `erdos_781`, `erdos_806`, `erdos_808`, `erdos_856`, `erdos_860`, `erdos_862`, `erdos_1047`, `erdos_1111`, `erdos_1195`, `erdos_126`, `euler_brick`
- Wave-3/4 (4): `erdos_127`, `erdos_437`, `erdos_615`, `erdos_1046`
- Wave-5 (31): `erdos_18`, `erdos_43`, `erdos_61`, `erdos_88`, `erdos_121`, `erdos_193`, `erdos_267`, `erdos_294`, `erdos_305`, `erdos_318`, `erdos_345`, `erdos_445`, `erdos_559`, `erdos_595`, `erdos_619`, `erdos_620`, `erdos_636`, `erdos_717`, `erdos_805`, `erdos_812`, `erdos_816`, `erdos_860_pomerance`, `erdos_868`, `erdos_965`, `erdos_997`, `erdos_1004`, `erdos_1010`, `erdos_1022`, `erdos_1084`, `erdos_1111_el_zahar`, `kourovka_20_49`

## Short Proofs Archive
- `short_proofs/`: 10 verified Lean 4.33.1 short proofs (`3 inline` + `7 hold_golf`) backed up for reference only (**not** Palomar submission targets).

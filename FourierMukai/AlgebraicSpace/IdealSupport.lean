/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.IntegralNoetherian
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdealOrderIso
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDevissageFiltration
import StacksFrontier.AlgebraicGeometry.Spaces.IdealSupportIrreducible
import StacksFrontier.AlgebraicGeometry.Spaces.PullbackIdealImageZeroLocus

/-!
# Supports of nonzero ideals on an integral algebraic space

Let `W` be an integral Noetherian algebraic space with generic point `η`, and `I` a nonzero
quasi-coherent sheaf of ideals of `𝒪_W`. The support of `I` is all of `|W|`, and the support of
`𝒪_W / I` does not contain `η`.

## Main results

* `FourierMukai.AlgebraicSpace.moduleSupportSet_ideal_eq_univ`: the support of `I`.
* `FourierMukai.AlgebraicSpace.notMem_moduleSupportSet_cokernel_ideal`: the support of `𝒪_W / I`.

## References

* [Lan26m] P. Lank, Lemma 3.6.

## Tags

integral, generic point, ideal, support, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W : AlgebraicSpaces B S hS}
  (hWi : IsIntegralSpace B S hS W.1) {I : QuasicoherentIdeals B S hS W} (hI : I.1 ≠ ⊥)

include hWi hI in
/-- **Lemma 3.6 (2)** (`lem:triangulated-integral`), the support of the ideal: a nonzero
quasi-coherent sheaf of ideals on an integral Noetherian algebraic space `W` has support `|W|`
(AxiomMath's `AlgebraicGeometry.Space.supportOfSheaf_quasicoherentIdeal_eq_univ`).

Source statement: "Let $\mathcal{I} \subseteq \mathcal{O}_W$ be a nonzero ideal. Then
$\operatorname{Supp}(\mathcal{I}) = |W|$ [...]." -/
@[paper Lan26m "lem:triangulated-integral" "(2)"]
theorem moduleSupportSet_ideal_eq_univ (hW : IsNoetherianSpace W) :
    moduleSupportSet B S hS W I.1.toSheafOfModules = Set.univ :=
  supportOfSheaf_quasicoherentIdeal_eq_univ B S hS W hW.2.2 hWi.1 hWi.2.2 I hI

include hWi hI in
/-- **Lemma 3.6 (2)** (`lem:triangulated-integral`), the support of the quotient: for a nonzero
quasi-coherent sheaf of ideals `I` on an integral algebraic space `W`, the support of `𝒪_W / I` does
not contain the generic point. It is the zero locus of `I`, whose complement is open and nonempty.

Source statement: "Let $\mathcal{I} \subseteq \mathcal{O}_W$ be a nonzero ideal. Then [...]
$\eta \not\in \operatorname{Supp}(\mathcal{O}_W/\mathcal{I})$." -/
@[paper Lan26m "lem:triangulated-integral" "(2, quotient)"]
theorem notMem_moduleSupportSet_cokernel_ideal {η : Pts W} (hη : IsGenericPoint η Set.univ) :
    η ∉ moduleSupportSet B S hS W
      (cokernel (C := Space.Modules.{u, u} B S hS W.1 W.2) I.1.ι) := by
  refine fun h ↦ ?_
  have h₁ : η ∈ idealZeroLocus B S hS W I.1 :=
    (supportOfSheaf_cokernel_ι_eq_idealZeroLocus B S hS W I.1).subset h
  exact h₁ ((hη.mem_open_set_iff (isOpen_idealUnitLocus B S hS W I.1)).2 (by
    simpa using idealUnitLocus_nonempty_of_ne_bot B S hS W hWi.1 I.1 hI))

end FourierMukai.AlgebraicSpace

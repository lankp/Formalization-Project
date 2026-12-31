/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Divisors.ReflexiveStalk.Basic
import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.IntegralNoetherian
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.GenericPointChart
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.StructureModuleHom
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSupportIrreducible
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PullbackIdealImageZeroLocus
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealCorrespondence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelCartesian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient

/-!
# Supports of nonzero ideals on an integral algebraic space

Let `W` be an integral Noetherian algebraic space with generic point `η`, and `I` a nonzero
quasi-coherent sheaf of ideals of `𝒪_W`. The support of `I` is all of `|W|`, and the support of
`𝒪_W / I` does not contain `η`.

## Main results

* `DCAG.AlgebraicSpace.moduleSupportSet_ideal_eq_univ`: the support of `I`.
* `DCAG.AlgebraicSpace.notMem_moduleSupportSet_cokernel_ideal`: the support of `𝒪_W / I`.

## References

* [Lan26m] P. Lank, Lemma 3.6.

## Tags

integral, generic point, ideal, support, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W : AlgebraicSpaces B S hS}
  (hWi : IsIntegralSpace B S hS W.1) {I : QuasicoherentIdeals B S hS W} (hI : I.1 ≠ ⊥)

include hWi hI in
/-- **Lemma 3.6 (2)** (`lem:triangulated-integral-ideal`), the support of the ideal: a nonzero
quasi-coherent sheaf of ideals on an integral Noetherian algebraic space `W` has support `|W|`
(AxiomMath's `AlgebraicGeometry.Space.supportOfSheaf_quasicoherentIdeal_eq_univ`).

Source statement: "Let $\mathcal{I} \subseteq \mathcal{O}_W$ be a nonzero ideal. Then
$\operatorname{Supp}(\mathcal{I}) = |W|$ [...]." -/
@[paper Lan26m "lem:triangulated-integral-ideal" "(ideal)"]
theorem moduleSupportSet_ideal_eq_univ (hW : IsNoetherianSpace W) :
    moduleSupportSet B S hS W I.1.toSheafOfModules = Set.univ :=
  supportOfSheaf_quasicoherentIdeal_eq_univ B S hS W hW.2.2 hWi.1 hWi.2.2 I hI

/-- Let `T` be an affine scheme and `j : T ⟶ W` an étale morphism to an algebraic space.  A
quasi-coherent module on `W` whose support meets the image of `T` has a nonzero section on `T`. -/
private theorem exists_section_ne_zero_of_mem_moduleSupportSet
    {T : BigFppfOver B S hS} (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    {j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ W} (hj : IsEtale B S hS j.hom)
    {M : Space.Modules.{u, u} B S hS W.1 W.2} (hM : M.IsQuasicoherentOnSite) {η : Pts W}
    (hηj : η ∈ Set.range (ptsMap j)) (hηM : η ∈ moduleSupportSet B S hS W M) :
    ∃ s : M.val.obj (op ((smallEtalePostcomp B S hS j hj).obj (idEtaleChart B S hS T))),
      s ≠ 0 := by
  by_contra h
  push Not at h
  let N := (etaleModulePullback B S hS j hj).obj M
  have hN : N.IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_etaleModulePullback B S hS j hj M hM
  have h0 : Subsingleton (N.val.obj (op (idEtaleChart B S hS T))) := subsingleton_of_forall_eq 0 h
  have hN0 : IsZero N := isZero_of_subsingleton_sections_terminal _
    (idEtaleChartIsTerminal B S hS T) hT N hN h0
  obtain ⟨y, rfl⟩ := hηj
  exact ((supportOfSheaf_eq_empty_iff_isZero.{u, u} B S hS _ _).2 hN0).le
    ((supportOfSheaf_toSheaf_etaleModulePullback.{u, u} B S hS j hj M).ge hηM)

include hWi hI in
/-- **Lemma 3.6 (2)** (`lem:triangulated-integral-ideal`), the support of the quotient: for a
nonzero quasi-coherent sheaf of ideals `I` on an integral Noetherian algebraic space `W`, the
support of `𝒪_W / I` does not contain the generic point.  On an affine open neighbourhood `Spec A`
of the generic point `I` has a nonzero section `s`, and `𝒪_W / I` vanishes on `D(s)`.

Source statement: "Let $\mathcal{I} \subseteq \mathcal{O}_W$ be a nonzero ideal. Then [...]
$\eta \not\in \operatorname{Supp}(\mathcal{O}_W/\mathcal{I})$." -/
@[paper Lan26m "lem:triangulated-integral-ideal" "(quotient)"]
theorem notMem_moduleSupportSet_cokernel_ideal (hW : IsNoetherianSpace W) {η : Pts W}
    (hη : IsGenericPoint η Set.univ) : η ∉ moduleSupportSet B S hS W
      (cokernel (C := Space.Modules.{u, u} B S hS W.1 W.2) I.1.ι) := by
  obtain ⟨T, j, hT, hj, hηj, -⟩ :=
    exists_isAffine_isOpenImmersion_mem_range hW hη isOpen_univ (Set.mem_univ η)
  obtain ⟨s, hs⟩ := exists_section_ne_zero_of_mem_moduleSupportSet hT
    (isEtale_of_isOpenImmersion B S hS hj) I.2 hηj
    ((moduleSupportSet_ideal_eq_univ hWi hI hW).ge (Set.mem_univ η))
  -- the ideal is the unit ideal on `D(s)`, which is open and nonempty
  have hD := idealUnitLocus_nonempty_of_exists_section_ne_zero B S hS W hWi.1 I.1 _ s.1 s.2
    fun h ↦ hs (Subtype.ext h)
  exact fun h ↦ (supportOfSheaf_cokernel_ι_eq_idealZeroLocus B S hS W I.1).subset h
    ((hη.mem_open_set_iff (isOpen_idealUnitLocus B S hS W I.1)).2 (by simpa using hD))

end DCAG.AlgebraicSpace

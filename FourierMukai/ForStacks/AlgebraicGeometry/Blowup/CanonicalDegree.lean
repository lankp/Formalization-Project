/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Defs
public import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalTwistComparison
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistedDirectSums
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexScheme
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.SingleUniqueness
import FourierMukai.ForStacks.AlgebraicGeometry.Blowup.ExceptionalAdjunctionDegree
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Dualizing
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.ShiftedModule
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.RegularConnected
import FourierMukai.ForStacks.RingTheory.AffineBlowup.RegularLocalRing
import StacksFrontier.AlgebraicGeometry.Blowup.ProjectivePushforwardTruncation
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.Orlov.CoherentAutoequivalence
import StacksFrontier.AlgebraicGeometry.PicardUFD.Affine
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.RingTheory.Koszul.TorResidueField
import StacksFrontier.RingTheory.NodalChart.Regularity
import StacksFrontier.RingTheory.RegularLocalRing.AssociatedGradedPolynomial

/-!
# The canonical sheaf of the blowup of a regular local ring in its closed point

Let `R` be a regular local ring of dimension $n + 1 \geq 2$, and
$b \colon X \to \operatorname{Spec} R$ the blowup of the closed point.  If `K` is a dualizing
complex of `R` and $b^!K$ is, up to a shift, the twist $\mathcal{O}_X(d)$, then $d = -n$.  With
$\mathcal{O}_X(-1) = \mathcal{O}_X(E)$ this says that $K_X = b^*K + nE$.

## Main results

* `Stacks.Blowup.exists_exceptional_iso_projectiveSpace`: the exceptional divisor over the closed
  point is $\mathbb{P}^n_\kappa$, for the residue field $\kappa$.
* `Stacks.Blowup.isIntegral_subscheme_exceptionalIdealData`: it is integral.
* `Stacks.Blowup.subschemeι_comp_toSpec`: this isomorphism is one over $\operatorname{Spec} R$.
* `Stacks.Blowup.eq_neg_of_properShriek_toSpec_iso`: if $b^!K \cong \mathcal{O}_X(d)[a]$, then
  $d = -n$.

## References

* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.Duality

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace Stacks.Blowup

section Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Let `ρ` identify the exceptional divisor of the blowup of $\operatorname{Spec} R$ in `I` with
$\mathbb{P}^n_{R/I}$.  Then `ρ` is a morphism over $\operatorname{Spec} R$. -/
theorem subschemeι_comp_toSpec {n : ℕ} (x : Fin (n + 1) → R) (hx : ∀ i, x i ∈ I)
    (hspan : I = Ideal.span (Set.range x))
    (ρ : (exceptionalIdealData I).subscheme ≅
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (R ⧸ I)))
    (hρ : (exceptionalIdealData I).subschemeι ≫ blowUpSpecToProjSpace I x hx hspan =
      ρ.hom ≫ Proj.map
        (Stacks.ProjectiveCohomology.polyGradedMap (Fin (n + 1)) (Ideal.Quotient.mk I))
        (Stacks.ProjectiveCohomology.irrelevant_le_map_polyGradedMap (Fin (n + 1))
          (Ideal.Quotient.mk I))) :
    (exceptionalIdealData I).subschemeι ≫ toSpec I =
      ρ.hom ≫ projToSpecCoeff (R ⧸ I) n ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  have h := (Stacks.ProjectiveCohomology.isPullback_projModelToSpec (n := n)
    (f := Ideal.Quotient.mk I)).w
  rw [← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    ← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec] at h
  rw [← blowUpSpecToProjSpace_comp_projSpaceToSpec I x hx hspan,
    projSpaceToSpec_eq_projToSpecCoeff, reassoc_of% hρ]
  exact congrArg (ρ.hom ≫ ·) h.symm

end Ideal

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- The exceptional divisor of the blowup of a regular local ring of dimension $n + 1$ in its
closed point is $\mathbb{P}^n_\kappa$, compatibly with the embedding of the blowup in
$\mathbb{P}^n_R$ by generators of the maximal ideal. -/
theorem exists_exceptional_iso_projectiveSpace {n : ℕ} (hR : ringKrullDim R = n + 1)
    (x : Fin (n + 1) → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hspan : maximalIdeal R = Ideal.span (Set.range x)) :
    ∃ ρ : (exceptionalIdealData (maximalIdeal R)).subscheme ≅
        AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (R ⧸ maximalIdeal R)),
      (exceptionalIdealData (maximalIdeal R)).subschemeι ≫
          blowUpSpecToProjSpace (maximalIdeal R) x hx hspan =
        ρ.hom ≫ Proj.map
          (Stacks.ProjectiveCohomology.polyGradedMap (Fin (n + 1))
            (Ideal.Quotient.mk (maximalIdeal R)))
          (Stacks.ProjectiveCohomology.irrelevant_le_map_polyGradedMap (Fin (n + 1))
            (Ideal.Quotient.mk (maximalIdeal R))) := by
  have hfr : (maximalIdeal R).spanFinrank = n + 1 := by
    exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hR
  have hlist : Ideal.ofList (List.ofFn x) = maximalIdeal R := by
    rw [hspan, Ideal.ofList]
    congr 1
    ext a
    exact List.mem_ofFn
  have hqr := IsRegularLocalRing.isQuasiRegular (List.ofFn x) hlist
    (by rw [List.length_ofFn, hfr])
  have hbij := AssociatedGraded.bijective_polyGradedHom _ _ hx hspan.symm
    ((Stacks.RingTheory.RegularIdealSheaf.bijective_associatedGradedMap_iff x).1
      ((Stacks.RingTheory.RegularIdealSheaf.isQuasiRegular_ofFn_iff x).1 hqr)).injective
  exact ⟨exceptionalIsoProjectiveSpace _ x hx hspan.symm hbij,
    subschemeι_comp_blowUpSpecToProjSpace _ x hx hspan hbij⟩

/-- The exceptional divisor of the blowup of a regular local ring in its closed point is
integral. -/
theorem isIntegral_subscheme_exceptionalIdealData {n : ℕ} (hR : ringKrullDim R = n + 1) :
    IsIntegral (exceptionalIdealData (maximalIdeal R)).subscheme := by
  obtain ⟨x, hx, -⟩ :=
    IsRegularLocalRing.exists_isKoszulRegular_span_eq_maximalIdeal_of_ringKrullDim_eq
      (R := R) (c := n + 1) (by exact_mod_cast hR)
  obtain ⟨ρ, -⟩ := exists_exceptional_iso_projectiveSpace hR x
    (fun i ↦ hx ▸ Ideal.subset_span ⟨i, rfl⟩) hx.symm
  have := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
    (R := R ⧸ maximalIdeal R) (n := n)
  exact .of_isIso ρ.inv

/-- A dualizing complex on the spectrum of a field is the structure sheaf in one degree. -/
private theorem exists_iso_unit_of_isField {κ : Type u} [CommRing κ] [IsNoetherianRing κ]
    (hκ : IsField κ) {K : DerivedCategory (Spec (CommRingCat.of κ)).Modules}
    (hK : IsDualizingComplex K) :
    ∃ a : ℤ, Nonempty (K ≅
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of κ)).Modules 0).obj
        (SheafOfModules.unit (Spec (CommRingCat.of κ)).ringCatSheaf))⟦a⟧) := by
  let : Field κ := hκ.toField
  obtain ⟨L, a, hL, ⟨e⟩⟩ := hK.exists_isInvertible_iso_shift
    (Stacks.isRegular_spec_of_isRegularRing κ)
  have : Stacks.SheafOfModules.IsInvertible (Spec (CommRingCat.of κ)).presheaf
    (Spec (CommRingCat.of κ)).ringCatIsSheaf L := hL
  obtain ⟨e'⟩ := Stacks.PicardUFD.isTrivial_of_isInvertible_spec κ L
  exact ⟨a, ⟨e ≪≫ (shiftFunctor _ a).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso e')⟩⟩

/-- The zero module on a nonempty scheme is not invertible. -/
private theorem not_isZero_of_isInvertible {X : Scheme.{u}} [Nonempty X] {L : X.Modules}
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L) : ¬IsZero L := by
  intro h
  let y := Classical.arbitrary X
  have := Stacks.AlgebraicGeometry.DerivedVarieties.Orlov.nontrivial_stalk_of_isInvertible L hL y
  let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y
  exact not_subsingleton (TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y)
    (AddCommGrpCat.subsingleton_of_isZero (F.map_isZero h))

/-- Let `R` be a regular local ring of dimension $n + 1$, `E` the exceptional divisor of the blowup
$b \colon X \to \operatorname{Spec} R$ of the closed point,
$\rho \colon E \cong \mathbb{P}^n_\kappa$ an isomorphism over $\operatorname{Spec} \kappa$, and
`K` a dualizing complex of `R`.  Then $i^!(b^!K)$, for $i \colon E \to X$, is
$\rho^*\mathcal{O}(-n - 1)$ in one degree. -/
private theorem exists_properShriek_subschemeι_iso {n : ℕ}
    (ρ : (exceptionalIdealData (maximalIdeal R)).subscheme ≅ AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (R ⧸ maximalIdeal R)))
    (hρ : (exceptionalIdealData (maximalIdeal R)).subschemeι ≫ toSpec (maximalIdeal R) =
      ρ.hom ≫ projToSpecCoeff (R ⧸ maximalIdeal R) n ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R))))
    {K : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))} (hK : IsDualizingComplex K.obj)
    [CompactSpace (exceptionalIdealData (maximalIdeal R)).subscheme]
    [QuasiSeparatedSpace (exceptionalIdealData (maximalIdeal R)).subscheme] :
    ∃ r : ℤ, Nonempty (((properShriek (exceptionalIdealData (maximalIdeal R)).subschemeι).obj
        ((properShriek (toSpec (maximalIdeal R))).obj K)).obj ≅
      ((DerivedCategory.singleFunctor _ 0).obj ((Scheme.Modules.pullback ρ.hom).obj
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (R ⧸ maximalIdeal R))
          (-n - 1))))⟦r⟧) := by
  let κ := R ⧸ maximalIdeal R
  have hκ : IsField κ := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance
  let j : Spec (CommRingCat.of κ) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R)))
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨r, ⟨e₁⟩⟩ := exists_iso_unit_of_isField hκ (isDualizingComplex_properShriek j K hK)
  obtain ⟨e₂⟩ := nonempty_properShriek_projToSpecCoeff_obj_iso κ n e₁
  obtain ⟨e₃⟩ := nonempty_properShriek_obj_iso_of_isIso ρ.hom e₂
  obtain ⟨f₁, -⟩ := existsUnique_iso_qcqsTrace_comp
    (exceptionalIdealData (maximalIdeal R)).subschemeι (toSpec (maximalIdeal R)) K
  obtain ⟨f₂, -⟩ := existsUnique_iso_qcqsTrace_comp ρ.hom (projToSpecCoeff κ n ≫ j) K
  obtain ⟨f₃, -⟩ := existsUnique_iso_qcqsTrace_comp (projToSpecCoeff κ n) j K
  exact ⟨_, ⟨(ObjectProperty.ι _).mapIso (f₁.symm ≪≫ eqToIso (by congr 2) ≪≫ f₂ ≪≫
    (properShriek ρ.hom).mapIso f₃) ≪≫ e₃⟩⟩

/-- **The degree of the canonical sheaf of the blowup of the closed point.**  Let `R` be a regular
local ring of dimension $n + 1$ with $n > 0$, let $b \colon X \to \operatorname{Spec} R$ be the
blowup of the closed point and `K` a dualizing complex of `R`.  If $b^!K \cong \mathcal{O}_X(d)[a]$,
then $d = -n$.  By the adjunction formula ([Stacks, Tag 0AA4]) the restriction of
$\mathcal{O}_X(d) \otimes \mathcal{O}_X(E)$ to $E = \mathbb{P}^n_\kappa$ is the dualizing sheaf
$\mathcal{O}(-n - 1)$. -/
theorem eq_neg_of_properShriek_toSpec_iso {n : ℕ} (hn : 0 < n) (hR : ringKrullDim R = n + 1)
    {K : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))} (hK : IsDualizingComplex K.obj)
    {d a : ℤ} (e : ((properShriek (toSpec (maximalIdeal R))).obj K).obj ≅
      ((DerivedCategory.singleFunctor (blowUpSpec (maximalIdeal R)).Modules 0).obj
        (blowUpTwist (maximalIdeal R) d))⟦a⟧) : d = -n := by
  obtain ⟨x, h, -⟩ :=
    IsRegularLocalRing.exists_isKoszulRegular_span_eq_maximalIdeal_of_ringKrullDim_eq
      (R := R) (c := n + 1) (by exact_mod_cast hR)
  have hspan := h.symm
  have hx (i) : x i ∈ maximalIdeal R := hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨ρ, hρ⟩ := exists_exceptional_iso_projectiveSpace hR x hx hspan
  have : IsLocallyNoetherian (blowUpSpec (maximalIdeal R)) :=
    LocallyOfFiniteType.isLocallyNoetherian (toSpec (maximalIdeal R))
  have : CompactSpace (exceptionalIdealData (maximalIdeal R)).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (exceptionalIdealData (maximalIdeal R)).subschemeι
  have : QuasiSeparatedSpace (exceptionalIdealData (maximalIdeal R)).subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (exceptionalIdealData (maximalIdeal R)).subschemeι
  have : Stacks.Ample.IsInvertibleModule _ (blowUpTwist (maximalIdeal R) d) :=
    isInvertible_blowUpTwist _ d
  obtain ⟨r, ⟨e₁⟩⟩ := exists_properShriek_subschemeι_iso ρ
    (subschemeι_comp_toSpec _ x hx hspan ρ hρ) hK
  obtain ⟨e₂⟩ := nonempty_properShriek_subschemeι_obj_iso
    (exceptionalIdealData (maximalIdeal R)) (blowUpTwist (maximalIdeal R) d) e
  have : Nonempty (exceptionalIdealData (maximalIdeal R)).subscheme :=
    ⟨ρ.inv (Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj _ n).nonempty.some⟩
  have := Stacks.PicardUFD.isInvertible_twistingSheaf (R ⧸ maximalIdeal R) n (-n - 1)
  obtain ⟨e₃⟩ := DerivedCategory.nonempty_iso_of_singleFunctor_shift_iso (e₂.symm ≪≫ e₁)
    (not_isZero_of_isInvertible (Stacks.Modules.isInvertible_pullback _ _))
  exact eq_neg_of_normal_tensor_iso _ hn x hx hspan ρ hρ d e₃

end Stacks.Blowup

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineQuadrupleConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleMorphismConverse
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineQuadrupleRoundTrip
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentAlgebraCongr

/-!
# Quadruples with the same classifying morphism

Let `S` be affine, `𝒜` a graded `𝒪_S`-algebra with quasi-coherent pieces, `A` its graded
ring of global sections and `U_d` the union of the opens `D₊(f)` of `Proj A` with `f` of degree
`d`.  Two quadruples over `T` whose graded maps are compatible with one morphism `T ⟶ U_d` are
strictly equivalent.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.toFun_comparisonFamily_laurentCongrIso`: the graded
  maps correspond under the isomorphism of the Laurent algebras.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.app_comp_eq_of_comparisonFamily_toFun`:
  graded maps over an affine base are determined by their values on global sections.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_of_isCompatible`: the
  strict equivalence.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry DCAG.RingedSpace
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.CoherentMulSections
open DCAG.AlgebraicGeometry.MorphismsIntoProj (pullbackTwist)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (IsCompatible psiSection unitorPow)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections mulSections)
open DCAG.AlgebraicGeometry.ProjTripleStructureMorphism (unitGlobal)
open DCAG.AlgebraicGeometry.ProjTripleMorphismConverse
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {T : Scheme.{u}} {M N : T.Modules}
  [DCAG.Ample.IsInvertibleModule T M] [DCAG.Ample.IsInvertibleModule T N]

/-- The isomorphisms of the tensor powers given by an isomorphism of Laurent algebras are compatible
with the product of global sections. -/
theorem mulSections_comparisonFamily (γ : laurent M ≅ laurent N) (p q : ℕ)
    (s : Γ(tensorPow M p, ⊤)) (t : Γ(tensorPow M q, ⊤)) :
    (comparisonFamily γ (p + q)).hom.app ⊤ (mulSections M s t)
      = mulSections N ((comparisonFamily γ p).hom.app ⊤ s)
          ((comparisonFamily γ q).hom.app ⊤ t) := by
  set x := (powCompare M p).hom.app ⊤ s with hx
  set y := (powCompare M q).hom.app ⊤ t with hy
  have hs : (powCompare M p).inv.app ⊤ x = s := powCompare_inv_app_hom_app M p s
  have ht : (powCompare M q).inv.app ⊤ y = t := powCompare_inv_app_hom_app M q t
  have hmulM : (powCompare M (p + q)).hom.app ⊤ (mulSections M s t)
      = (DCAG.SheafOfModules.TensorPower.mulBilinear T.presheaf (hStruct T) M
          (p : ℤ) (q : ℤ)).app (op ⊤) x y := by
    rw [← hs, ← ht, mulSections_mulBilinear M p q x y]
    exact powCompare_hom_app_inv_app M (p + q) _
  have key : (γ.hom.app ((p : ℤ) + (q : ℤ))).val.app (op (⊤ : Opens T.toRingedSpace.carrier))
        ((DCAG.SheafOfModules.TensorPower.mulBilinear T.presheaf (hStruct T) M
          (p : ℤ) (q : ℤ)).app (op ⊤) x y)
      = (DCAG.SheafOfModules.TensorPower.mulBilinear T.presheaf (hStruct T) N
          (p : ℤ) (q : ℤ)).app (op ⊤)
            ((γ.hom.app (p : ℤ)).val.app (op ⊤) x) ((γ.hom.app (q : ℤ)).val.app (op ⊤) y) :=
    γ.hom.map_mul (p : ℤ) (q : ℤ) (op ⊤) x y
  have hstep : (γ.hom.app ((p : ℤ) + (q : ℤ))).val.app
        (op (⊤ : Opens T.toRingedSpace.carrier))
        ((powCompare M (p + q)).hom.app ⊤ (mulSections M s t))
      = (DCAG.SheafOfModules.TensorPower.mulBilinear T.presheaf (hStruct T) N
          (p : ℤ) (q : ℤ)).app (op ⊤)
            ((γ.hom.app (p : ℤ)).val.app (op ⊤) x) ((γ.hom.app (q : ℤ)).val.app (op ⊤) y) :=
    (congrArg (fun z ↦ (γ.hom.app ((p : ℤ) + (q : ℤ))).val.app
      (op (⊤ : Opens T.toRingedSpace.carrier)) z) hmulM).trans key
  refine (comparisonFamily_hom_app γ (p + q) (mulSections M s t)).trans ?_
  refine (congrArg (fun z ↦ (powCompare N (p + q)).inv.app ⊤ z) hstep).trans ?_
  refine (mulSections_mulBilinear N p q
    ((γ.hom.app (p : ℤ)).val.app (op ⊤) x) ((γ.hom.app (q : ℤ)).val.app (op ⊤) y)).symm.trans ?_
  rw [comparisonFamily_hom_app γ p s, comparisonFamily_hom_app γ q t]

/-- If the component of degree `0` is the identity, `comparisonFamily` preserves the unit section.
-/
private theorem comparisonFamily_zero_unitGlobal (γ : laurent M ≅ laurent N)
    (h0 : γ.hom.app 0 = CategoryStruct.id _) :
    (comparisonFamily γ 0).hom.app ⊤ (unitGlobal M) = unitGlobal N := by
  have hid : ∀ z, (γ.hom.app ((0 : ℕ) : ℤ)).val.app
      (op (⊤ : Opens T.toRingedSpace.carrier)) z = z := by
    have hz : γ.hom.app ((0 : ℕ) : ℤ) = CategoryStruct.id _ := h0
    exact fun z ↦ congrArg (fun φ ↦ (SheafOfModules.Hom.val φ).app
      (op (⊤ : Opens T.toRingedSpace.carrier)) z) hz
  refine Function.LeftInverse.injective (powCompare_inv_app_hom_app N 0)
    (Eq.trans ?_ (powCompare_zero_globalSection_id N).symm)
  refine Eq.trans (congrArg (fun z ↦ (powCompare N 0).hom.app ⊤ z)
    (comparisonFamily_hom_app γ 0 (unitGlobal M))) ?_
  refine (powCompare_hom_app_inv_app N 0 _).trans ?_
  exact (hid _).trans (powCompare_zero_globalSection_id M)

/-- The component of degree `0` of the isomorphism of Laurent algebras given by an isomorphism of
modules is the identity. -/
private theorem laurentCongrIso_app_zero (β : M ≅ N) :
    (laurentCongrIso β).hom.app 0 = CategoryStruct.id _ := rfl

/-- In degree one, the isomorphism of tensor powers given by an isomorphism `β` of modules is `β`.
-/
private theorem unitorPow_comparisonFamily_laurentCongrIso_one (β : M ≅ N)
    (y : Γ(tensorPow M 1, ⊤)) :
    (unitorPow N).hom.app ⊤ ((comparisonFamily (laurentCongrIso β) 1).hom.app ⊤ y)
      = β.hom.app ⊤ ((unitorPow M).hom.app ⊤ y) :=
  unitorPow_comparisonFamily_one β (laurentCongrIso β)
    (fun u ↦ val_app_of_eq_comp_inv ((laurentCongrIso β).hom.app 1) (onePowIso M).hom β.hom
      (onePowIso N) ⊤ u (laurentCongrIso_app_one β)) y

section Degreewise

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ}

/-- Let `ψ` and `ψ'` be graded maps for `L` and `L'` that are compatible with one morphism
`φ : T ⟶ U_d`, through isomorphisms `α : φ^*𝒪(d) ≅ L` and `α' : φ^*𝒪(d) ≅ L'`.  Then the isomorphism
of Laurent algebras given by `α⁻¹ ≫ α'` carries `ψ` to `ψ'`. -/
theorem toFun_comparisonFamily_laurentCongrIso {ψ : VeroneseSections 𝒜 d M}
    {ψ' : VeroneseSections 𝒜 d N}
    (hgen : ⨆ g : 𝒜 d, nonvanishingOpen T M (psiSection 𝒜 ψ g) = ⊤)
    (hgen' : ⨆ g : 𝒜 d, nonvanishingOpen T N (psiSection 𝒜 ψ' g) = ⊤)
    {φ : T ⟶ (degreeOpen 𝒜 d).toScheme} {α : pullbackTwist 𝒜 φ (d : ℤ) ≅ M}
    {α' : pullbackTwist 𝒜 φ (d : ℤ) ≅ N}
    (hp : IsCompatible 𝒜 ψ ⟨φ, α⟩) (hp' : IsCompatible 𝒜 ψ' ⟨φ, α'⟩) (n : ℕ)
    (x : 𝒜 (n * d)) :
    (comparisonFamily (laurentCongrIso (α.symm ≪≫ α')) n).hom.app ⊤ (ψ.toFun n x)
      = ψ'.toFun n x :=
  toFun_of_pow_of_isoFamily 𝒜 hgen hp hp'
    (comparisonFamily (laurentCongrIso (α.symm ≪≫ α'))) n
    (fun g ↦ pow_of_isCompatible_of_isoFamily 𝒜 hgen hgen'
      (comparisonFamily (laurentCongrIso (α.symm ≪≫ α')))
      (mulSections_comparisonFamily (laurentCongrIso (α.symm ≪≫ α')))
      (comparisonFamily_zero_unitGlobal (laurentCongrIso (α.symm ≪≫ α'))
        (laurentCongrIso_app_zero (α.symm ≪≫ α')))
      (unitorPow_comparisonFamily_laurentCongrIso_one (α.symm ≪≫ α')) hp hp' n g.2) x

end Degreewise

section Morphisms

variable {S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- Over an affine base, if the pieces of `𝒜` are quasi-coherent, a homomorphism `γ` of Laurent
algebras carries `ψ` to `ψ'` if it does so on global sections. -/
theorem Twisting.app_comp_eq_of_globalSectionHom [IsAffine S]
    (hqc : ∀ i : ℤ, (AffineTwisting.pieceMod A i).IsQuasicoherent)
    {ψ : Twisting f A d M} {ψ' : Twisting f A d N} (γ : laurent M ⟶ laurent N)
    (h : ∀ (i : ℤ) (y : (A.piece (i * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier))),
      (γ.app i).val.app (op (⊤ : Opens T.toRingedSpace.carrier)) (ψ.globalSectionHom i y)
        = ψ'.globalSectionHom i y)
    (i : ℤ) : ψ.app i ≫ γ.app i = ψ'.app i := by
  let := hqc (i * d)
  refine AffineHomRecovery.hom_ext f (AffineTwisting.pieceMod A (i * d))
    ((laurent N).piece i) fun x ↦ ?_
  refine Eq.trans (SheafOfModules.comp_val_app_apply (ψ.app i) (γ.app i) _ _).symm ?_
  refine Eq.trans (congrArg
    (fun z ↦ (γ.app i).val.app (op (⊤ : Opens T.toRingedSpace.carrier)) z)
    (Twisting.globalSectionHom_eq_sectionHom ψ i x)).symm ?_
  exact (h i x).trans (Twisting.globalSectionHom_eq_sectionHom ψ' i x)

end Morphisms

section Quadruple

variable {S : Scheme.{u}} {f : T ⟶ S} {B : SheafGradedAlgebra S} {k : ℕ}

/-- If `γ` carries the graded map induced by `ψ` to that induced by `ψ'` in degree `n`, it carries
`ψ` to `ψ'` on global sections in degree `n`. -/
theorem Twisting.globalSectionHom_of_comparisonFamily_toFun
    (ψ : Twisting f (situationAlgebra B) (k : ℤ) M)
    (ψ' : Twisting f (situationAlgebra B) (k : ℤ) N) (γ : laurent M ≅ laurent N) (n : ℕ)
    (hsq : ∀ x : B.grading (⊤ : S.Opens) (n * k),
      (comparisonFamily γ n).hom.app ⊤ ((veroneseSections ψ).toFun n x)
        = (veroneseSections ψ').toFun n x)
    (y : ((situationAlgebra B).piece ((n : ℤ) * (k : ℤ))).val.obj
      (op (⊤ : Opens S.toRingedSpace.carrier))) :
    (γ.hom.app (n : ℤ)).val.app (op (⊤ : Opens T.toRingedSpace.carrier))
        (ψ.globalSectionHom (n : ℤ) y)
      = ψ'.globalSectionHom (n : ℤ) y := by
  have ha : ((B.ofGrading ⊤ (n * k) y : B.grading (⊤ : S.Opens) (n * k)) :
      B.sectionRing ⊤) (n * k) = y :=
    DirectSum.of_eq_same (β := B.sectionPieces ⊤) (n * k) y
  have e1 : (veroneseSections ψ).toFun n (B.ofGrading ⊤ (n * k) y)
      = (powCompare M n).inv.app ⊤ (ψ.globalSectionHom (n : ℤ) y) :=
    congrArg (veroneseRaw ψ n) ha
  have e1' : (veroneseSections ψ').toFun n (B.ofGrading ⊤ (n * k) y)
      = (powCompare N n).inv.app ⊤ (ψ'.globalSectionHom (n : ℤ) y) :=
    congrArg (veroneseRaw ψ' n) ha
  refine Function.LeftInverse.injective (powCompare_hom_app_inv_app N n) ?_
  refine Eq.trans ?_ ((hsq (B.ofGrading ⊤ (n * k) y)).trans e1')
  refine Eq.trans ?_ (congrArg (fun z ↦ (comparisonFamily γ n).hom.app ⊤ z) e1).symm
  refine Eq.trans ?_ (comparisonFamily_hom_app γ n
    ((powCompare M n).inv.app ⊤ (ψ.globalSectionHom (n : ℤ) y))).symm
  exact congrArg (fun z ↦ (powCompare N n).inv.app ⊤
      ((γ.hom.app (n : ℤ)).val.app (op (⊤ : Opens T.toRingedSpace.carrier)) z))
    (powCompare_hom_app_inv_app M n (ψ.globalSectionHom (n : ℤ) y)).symm

/-- Over an affine base, an isomorphism `γ` of Laurent algebras carries `ψ` to `ψ'` if it carries
the induced graded map of `ψ` to that of `ψ'`. -/
theorem Twisting.app_comp_eq_of_comparisonFamily_toFun [IsAffine S] (hk : 0 < k)
    (ψ : Twisting f (situationAlgebra B) (k : ℤ) M)
    (ψ' : Twisting f (situationAlgebra B) (k : ℤ) N) (γ : laurent M ≅ laurent N)
    (hsq : ∀ (n : ℕ) (x : B.grading (⊤ : S.Opens) (n * k)),
      (comparisonFamily γ n).hom.app ⊤ ((veroneseSections ψ).toFun n x)
        = (veroneseSections ψ').toFun n x)
    (i : ℤ) : ψ.app i ≫ γ.hom.app i = ψ'.app i := by
  refine Twisting.app_comp_eq_of_globalSectionHom (fun j ↦ B.isQuasicoherent j) γ.hom
    (fun j y ↦ ?_) i
  match j with
  | .ofNat n => exact Twisting.globalSectionHom_of_comparisonFamily_toFun ψ ψ' γ n (hsq n) y
  | .negSucc m =>
      have hy : y = 0 :=
        AffineTripleSections.sections_eq_zero_of_neg B hk (Int.negSucc_lt_zero m) y
      rw [hy, map_zero, map_zero, map_zero]

/-- Over an affine base, two quadruples whose graded maps are compatible with the same morphism
`T ⟶ U_d` are strictly equivalent. -/
theorem Quadruple.strictlyEquivalent_of_isCompatible [IsAffine S] (hk : 0 < k)
    (P Q : Quadruple f (situationAlgebra B) (k : ℤ))
    (hgenP : ⨆ g : B.grading (⊤ : S.Opens) k, nonvanishingOpen T P.L
      (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections P.twisting) g) = ⊤)
    (hgenQ : ⨆ g : B.grading (⊤ : S.Opens) k, nonvanishingOpen T Q.L
      (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections Q.twisting) g) = ⊤)
    {φ : T ⟶ (degreeOpen (B.grading (⊤ : S.Opens)) k).toScheme}
    {α : pullbackTwist (B.grading (⊤ : S.Opens)) φ (k : ℤ) ≅ P.L}
    {α' : pullbackTwist (B.grading (⊤ : S.Opens)) φ (k : ℤ) ≅ Q.L}
    (hp : IsCompatible (B.grading (⊤ : S.Opens)) (veroneseSections P.twisting) ⟨φ, α⟩)
    (hp' : IsCompatible (B.grading (⊤ : S.Opens)) (veroneseSections Q.twisting) ⟨φ, α'⟩) :
    Quadruple.StrictlyEquivalent P Q :=
  (Quadruple.strictlyEquivalent_iff_exists_hom P Q).mpr
    ⟨laurentCongrIso (α.symm ≪≫ α'),
      Twisting.app_comp_eq_of_comparisonFamily_toFun hk P.twisting Q.twisting
        (laurentCongrIso (α.symm ≪≫ α'))
        (toFun_comparisonFamily_laurentCongrIso (B.grading (⊤ : S.Opens)) hgenP hgenQ hp hp')⟩

end Quadruple

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

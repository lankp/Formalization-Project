/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineTripleSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexVanishingDifferential
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.CoherentMulSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpenRepresents
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleClassifyingMorphism
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleDegreeZeroScalar
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleUnitSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionComponent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineTwisting
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeronese
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Union
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic

/-!
# The graded map of sheaves given by a triple over an affine base

Let `S` be affine, `𝒜` a graded `𝒪_S`-algebra with quasi-coherent pieces, `A` its graded
ring of global sections and `U_d` the union of the opens `D₊(f)` of `Proj A` with `f` of degree
`d`.  A triple over `T` is an invertible module `L` with a graded map `ψ` from `A^{(d)}` to its ring
of sections whose values in degree one generate `L`.  In degree `0` it gives a morphism `f : T ⟶ S`,
and `ψ` is a family of linear maps on global sections.  These extend to a homomorphism
`f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}` of graded algebras.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.structureHom`: the morphism
  `T ⟶ S`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.sectionsMapInt`: the linear
  maps on global sections, in every integral degree.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.twisting`: the homomorphism of
  graded algebras.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.twisting_app_pullbackUnit`: its
  values on the pullbacks of global sections.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (psiSection)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open DCAG.AlgebraicGeometry.ProjTripleStructureMorphism (degreeZeroHom unitGlobal)
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsSMulCommClassΓ
  DCAG.Algebraization.sectionsModuleΓPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafVal

variable {T S : Scheme.{u}} (B : SheafGradedAlgebra S) {d : ℕ} {L : T.Modules}
  [DCAG.Ample.IsInvertibleModule T L] (ψ : VeroneseSections (B.grading (⊤ : S.Opens)) d L)
  (hgen : (⨆ g : B.grading (⊤ : S.Opens) d,
    nonvanishingOpen T L (psiSection (B.grading (⊤ : S.Opens)) ψ g)) = ⊤)

/-- The map from the functions on `S` to the part of degree zero of `A`. -/
def structureRingHom : Γ(S, ⊤) ⟶ CommRingCat.of (B.grading (⊤ : S.Opens) 0) :=
  CommRingCat.ofHom (B.gradeZeroHom ⊤)

include hgen

/-- If the values of `ψ` in degree one generate `L`, then `ψ` sends `1` to the unit section. -/
theorem toFun_zero_eq_unitGlobal (a : B.grading (⊤ : S.Opens) (0 * d))
    (ha : (a : B.sectionRing (⊤ : S.Opens)) = 1) : ψ.toFun 0 a = unitGlobal L :=
  DCAG.AlgebraicGeometry.ProjTripleUnitSection.toFun_zero_eq_unitGlobal
    (B.grading (⊤ : S.Opens)) ψ hgen a ha

/-- The morphism `T ⟶ S` given by the composite `Γ(S, 𝒪_S) → A₀ → Γ(T, 𝒪_T)`. -/
def structureHom [IsAffine S] : T ⟶ S :=
  ProjTripleDegreeZeroScalar.structureMorphism (B.grading (⊤ : S.Opens)) ψ
    (toFun_zero_eq_unitGlobal B ψ hgen) (structureRingHom B)

/-- The map that `structureHom` induces on functions. -/
theorem structureHom_appTop [IsAffine S] :
    (structureHom B ψ hgen).appTop
      = structureRingHom B ≫ CommRingCat.ofHom
          (degreeZeroHom (B.grading (⊤ : S.Opens)) ψ (toFun_zero_eq_unitGlobal B ψ hgen)) :=
  ProjTripleDegreeZeroScalar.structureMorphism_appTop _ _ _ _

/-- The linear map from the global sections of `𝒜_{nd}` to those of `L^{⊗ n}` given by `ψ`, for a
natural number `n`. -/
def sectionsMap [IsAffine S] (n : ℕ) :
    Γ(AffineTwisting.pieceMod (situationAlgebra B) ((n : ℤ) * (d : ℤ)), ⊤) →ₗ[Γ(S, ⊤)]
      AffineTwisting.laurentSections (structureHom B ψ hgen) L (n : ℤ) where
  toFun y := (powCompare L n).hom.app ⊤ (ψ.toFun n (B.ofGrading ⊤ (n * d) y))
  map_add' y z :=
    (congrArg ((powCompare L n).hom.app ⊤)
      (map_add ((ψ.toFun n).comp (B.ofGrading ⊤ (n * d))) y z)).trans (map_add _ _ _)
  map_smul' r y := by
    have key : ψ.toFun n (B.ofGrading ⊤ (n * d) (r • y))
        = (structureHom B ψ hgen).appTop r • ψ.toFun n (B.ofGrading ⊤ (n * d) y) :=
      ProjTripleDegreeZeroScalar.toFun_mul_appTop (B.grading (⊤ : S.Opens)) ψ
        (toFun_zero_eq_unitGlobal B ψ hgen) (structureRingHom B) n r
        (B.ofGrading ⊤ (n * d) y) (B.ofGrading ⊤ (n * d) (r • y))
        (B.coe_ofGrading_smul ⊤ r y)
    exact (congrArg ((powCompare L n).hom.app ⊤) key).trans
      ((Scheme.Modules.Hom.app_smul (powCompare L n).hom _ _).trans rfl)

/-- The value of `sectionsMap` is that of `ψ`, read in the integral tensor power. -/
@[simp]
theorem sectionsMap_apply [IsAffine S] (n : ℕ)
    (y : Γ(AffineTwisting.pieceMod (situationAlgebra B) ((n : ℤ) * (d : ℤ)), ⊤)) :
    sectionsMap B ψ hgen n y
      = (powCompare L n).hom.app ⊤ (ψ.toFun n (B.ofGrading ⊤ (n * d) y)) :=
  rfl

omit hgen in
/-- For `d > 0` and `i < 0`, the global sections of `𝒜_{id}` are zero. -/
theorem sections_eq_zero_of_neg (hd : 0 < d) {i : ℤ} (hi : i < 0)
    (y : Γ(AffineTwisting.pieceMod (situationAlgebra B) (i * (d : ℤ)), ⊤)) : y = 0 :=
  DCAG.SheafOfModules.section_eq_zero_of_isZero
    (B.negative_isZero (i * (d : ℤ)) (mul_neg_of_neg_of_pos hi (by exact_mod_cast hd)))
    (op (⊤ : Opens S.toRingedSpace.carrier)) y

/-- The linear map from the global sections of `𝒜_{id}` to those of `L^{⊗ i}`, for every integer
`i`.  It is zero for `i < 0`. -/
def sectionsMapInt [IsAffine S] : ∀ i : ℤ,
    Γ(AffineTwisting.pieceMod (situationAlgebra B) (i * (d : ℤ)), ⊤) →ₗ[Γ(S, ⊤)]
      AffineTwisting.laurentSections (structureHom B ψ hgen) L i
  | .ofNat n => sectionsMap B ψ hgen n
  | .negSucc _ => 0

/-- In degree `n ≥ 0`, the map `sectionsMapInt` is `sectionsMap`. -/
@[simp]
theorem sectionsMapInt_natCast [IsAffine S] (n : ℕ) :
    sectionsMapInt B ψ hgen (n : ℤ) = sectionsMap B ψ hgen n :=
  rfl

omit hgen in
/-- The inclusions of the pieces into the graded ring are compatible with the isomorphisms given by
equal degrees. -/
theorem of_eqToHom_piece {i j : ℕ} (hij : i = j)
    (p : (situationAlgebra B).piece ((i : ℕ) : ℤ) = (situationAlgebra B).piece ((j : ℕ) : ℤ))
    (w : B.sectionPieces ⊤ i) :
    DirectSum.of (B.sectionPieces ⊤) j
        ((eqToHom p).val.app (op (⊤ : Opens S.toRingedSpace.carrier)) w)
      = DirectSum.of (B.sectionPieces ⊤) i w := by
  subst hij
  rfl

omit hgen in
/-- The product of global sections of `𝒜^{(d)}` is the product in `A`. -/
theorem coe_ofGrading_algebraMul (n m : ℕ)
    (s : Γ(AffineTwisting.pieceMod (situationAlgebra B) ((n : ℤ) * (d : ℤ)), ⊤))
    (t : Γ(AffineTwisting.pieceMod (situationAlgebra B) ((m : ℤ) * (d : ℤ)), ⊤)) :
    ((B.ofGrading ⊤ ((n + m) * d)
          (AffineTwisting.algebraMul (situationAlgebra B) (d : ℤ) (n : ℤ) (m : ℤ) s t) :
        B.grading ⊤ ((n + m) * d)) : B.sectionRing ⊤)
      = ((B.ofGrading ⊤ (n * d) s : B.grading ⊤ (n * d)) : B.sectionRing ⊤)
        * ((B.ofGrading ⊤ (m * d) t : B.grading ⊤ (m * d)) : B.sectionRing ⊤) :=
  (of_eqToHom_piece B (add_mul n m d).symm _ _).trans
    (DirectSum.of_mul_of (A := B.sectionPieces ⊤) s t).symm

/-- The maps `sectionsMapInt` are multiplicative. -/
theorem laurentMul_sectionsMapInt [IsAffine S] (hd : 0 < d) (i j : ℤ)
    (s : Γ(AffineTwisting.pieceMod (situationAlgebra B) (i * (d : ℤ)), ⊤))
    (t : Γ(AffineTwisting.pieceMod (situationAlgebra B) (j * (d : ℤ)), ⊤)) :
    AffineTwisting.laurentMul (structureHom B ψ hgen) L i j
        (sectionsMapInt B ψ hgen i s) (sectionsMapInt B ψ hgen j t)
      = sectionsMapInt B ψ hgen (i + j)
          (AffineTwisting.algebraMul (situationAlgebra B) (d : ℤ) i j s t) := by
  match i, j with
  | .negSucc k, j =>
      obtain rfl := sections_eq_zero_of_neg B hd (Int.negSucc_lt_zero k) s
      rw [map_zero, AffineTwisting.algebraMul_zero_left, map_zero]
      exact AffineTwisting.laurentMul_zero_left _ _ _ _ _
  | .ofNat n, .negSucc k =>
      obtain rfl := sections_eq_zero_of_neg B hd (Int.negSucc_lt_zero k) t
      rw [map_zero, AffineTwisting.algebraMul_zero_right, map_zero]
      exact AffineTwisting.laurentMul_zero_right _ _ _ _ _
  | .ofNat n, .ofNat m =>
      have hmul := ψ.map_mul n m (B.ofGrading ⊤ (n * d) s) (B.ofGrading ⊤ (m * d) t)
        (B.ofGrading ⊤ ((n + m) * d)
          (AffineTwisting.algebraMul (situationAlgebra B) (d : ℤ) (n : ℤ) (m : ℤ) s t))
        (coe_ofGrading_algebraMul B n m s t)
      refine Eq.trans (DCAG.AlgebraicGeometry.CoherentMulSections.mulBilinear_mulSections L n m
        (ψ.toFun n (B.ofGrading ⊤ (n * d) s)) (ψ.toFun m (B.ofGrading ⊤ (m * d) t))) ?_
      exact congrArg ((powCompare L (n + m)).hom.app ⊤) hmul.symm

/-- The map `sectionsMapInt` of degree `0` preserves the unit. -/
theorem sectionsMapInt_algebraOne [IsAffine S] :
    sectionsMapInt B ψ hgen 0 (AffineTwisting.algebraOne (situationAlgebra B) (d : ℤ))
      = AffineTwisting.laurentOne (structureHom B ψ hgen) L := by
  have hcomp : (powCompare L 0).hom.app ⊤ (unitGlobal L) = (1 : Γ(T, ⊤)) :=
    DCAG.AlgebraicGeometry.CoherentMulSections.powCompare_zero_globalSection_id L
  have h1 : ((B.ofGrading ⊤ (0 * d)
        (AffineTwisting.algebraOne (situationAlgebra B) (d : ℤ)) : B.grading ⊤ (0 * d)) :
      B.sectionRing ⊤) = 1 :=
    (of_eqToHom_piece B (Nat.zero_mul d).symm _ _).trans
      (DirectSum.one_def (A := B.sectionPieces ⊤)).symm
  have h2 : ψ.toFun 0 (B.ofGrading ⊤ (0 * d)
      (AffineTwisting.algebraOne (situationAlgebra B) (d : ℤ))) = unitGlobal L :=
    toFun_zero_eq_unitGlobal B ψ hgen _ h1
  exact (congrArg ((powCompare L 0).hom.app ⊤) h2).trans hcomp

/-- The homomorphism `f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}` of graded algebras given by a triple. -/
def twisting [IsAffine S] (hd : 0 < d) :
    Twisting (structureHom B ψ hgen) (situationAlgebra B) (d : ℤ) L :=
  AffineTwisting.ofSections (structureHom B ψ hgen) (situationAlgebra B) (d : ℤ) L
    (fun i ↦ B.isQuasicoherent i) (sectionsMapInt B ψ hgen)
    (laurentMul_sectionsMapInt B ψ hgen hd) (sectionsMapInt_algebraOne B ψ hgen)

/-- The value of `twisting` on the pullback of a global section `x` of `𝒜_{id}` is
`sectionsMapInt B ψ hgen i x`. -/
theorem twisting_app_pullbackUnit [IsAffine S] (hd : 0 < d) (i : ℤ)
    (x : Γ(AffineTwisting.pieceMod (situationAlgebra B) (i * (d : ℤ)), ⊤)) :
    ((twisting B ψ hgen hd).app i).val.app
        ((RingedSpaceModuleAdjunction.opensMap
          (ringedSpaceHom (structureHom B ψ hgen))).op.obj (op ⊤))
        (DCAG.RingedSpace.pullbackUnit (ringedSpaceHom (structureHom B ψ hgen))
          ((situationAlgebra B).piece (i * (d : ℤ))) (op ⊤) x)
      = sectionsMapInt B ψ hgen i x :=
  AffineTwisting.ofSections_app_pullbackUnit (structureHom B ψ hgen) (situationAlgebra B) (d : ℤ) L
    (fun j ↦ B.isQuasicoherent j) (sectionsMapInt B ψ hgen)
    (laurentMul_sectionsMapInt B ψ hgen hd) (sectionsMapInt_algebraOne B ψ hgen) i x

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections

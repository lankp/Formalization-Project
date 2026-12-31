/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineQuadrupleBijection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Preliminaries.Categories.Monoidal.TensorPow
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineClassifyingRoundTrip
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineQuadrupleConverse

/-!
# Quadruples over an affine base and morphisms to an open of `Proj`

Let `S` be an affine scheme, `𝒜` a quasi-coherent graded algebra on `S`, `A = Γ(S, 𝒜)` and `d ≥ 1`.
The set `F_d(T)` of strict equivalence classes of quadruples `(d, f : T ⟶ S, L, ψ)` is in bijection
with the set of morphisms from `T` to the open `U_d` of `Proj A`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.fdEquiv`: the bijection.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.fdOfHom_classifyingHomOfClass`: the
  composite `F_d(T) ⟶ Mor(T, U_d) ⟶ F_d(T)` is the identity.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AmplePullbackPart1 (natTensorPowCongr)
open DCAG.AlgebraicGeometry.MorphismsIntoProj (pullbackTwist)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (IsCompatible psiSection)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open DCAG.AlgebraicGeometry.ProjTripleStructureMorphism (degreeZeroHom divUnit zeroVeronese)
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {T S : Scheme.{u}} {B : SheafGradedAlgebra S} {k : ℕ} {f : T ⟶ S}

/-! ### The base morphism of a triple sees only its degree-zero component -/

/-- Strictly equivalent triples have the same component of degree zero. -/
theorem AffineTripleSections.toFun_zero_eq_of_sectionsEquiv {L L' : T.Modules}
    {χ : VeroneseSections (B.grading (⊤ : S.Opens)) k L}
    {χ' : VeroneseSections (B.grading (⊤ : S.Opens)) k L'}
    (h : DCAG.AlgebraicGeometry.ProjTripleClassifying.SectionsEquiv
      (B.grading (⊤ : S.Opens)) χ χ')
    (a : B.grading (⊤ : S.Opens) (0 * k)) : χ.toFun 0 a = χ'.toFun 0 a := by
  obtain ⟨β, hβ⟩ := h
  refine Eq.trans ?_ (hβ 0 a)
  change χ.toFun 0 a = (Iso.refl (tensorPow L 0)).hom.app ⊤ (χ.toFun 0 a)
  rw [Iso.refl_hom, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]

/-- The morphism `T ⟶ S` given by a triple over an affine base depends only on the component of
degree zero. -/
theorem AffineTripleSections.structureHom_eq_of_toFun_zero_eq [IsAffine S] {L L' : T.Modules}
    [DCAG.Ample.IsInvertibleModule T L] [DCAG.Ample.IsInvertibleModule T L']
    (χ : VeroneseSections (B.grading (⊤ : S.Opens)) k L)
    (χ' : VeroneseSections (B.grading (⊤ : S.Opens)) k L')
    (hgen : (⨆ g : B.grading (⊤ : S.Opens) k,
      nonvanishingOpen T L (psiSection (B.grading (⊤ : S.Opens)) χ g)) = ⊤)
    (hgen' : (⨆ g : B.grading (⊤ : S.Opens) k,
      nonvanishingOpen T L' (psiSection (B.grading (⊤ : S.Opens)) χ' g)) = ⊤)
    (h0 : ∀ a : B.grading (⊤ : S.Opens) (0 * k), χ.toFun 0 a = χ'.toFun 0 a) :
    AffineTripleSections.structureHom B χ hgen
      = AffineTripleSections.structureHom B χ' hgen' := by
  refine (DCAG.RelativeSpec.affineHomEquiv S T).injective ?_
  change (AffineTripleSections.structureHom B χ hgen).appTop
      = (AffineTripleSections.structureHom B χ' hgen').appTop
  rw [AffineTripleSections.structureHom_appTop, AffineTripleSections.structureHom_appTop]
  refine congrArg (fun θ : (B.grading (⊤ : S.Opens) 0) →+* Γ(T, ⊤) ↦
    AffineTripleSections.structureRingHom B ≫ CommRingCat.ofHom θ) (RingHom.ext fun z ↦ ?_)
  change divUnit (χ.toFun 0 (zeroVeronese (B.grading (⊤ : S.Opens)) k z))
      = divUnit (χ'.toFun 0 (zeroVeronese (B.grading (⊤ : S.Opens)) k z))
  exact congrArg (fun x : Γ(tensorPow L 0, ⊤) ↦ divUnit x) (h0 _)

/-! ### Equality of two classes in `F_d(T)` -/

/-- Let `Q` and `P` be quadruples over equal morphisms, and let their triples belong to morphisms
`φ` and `φ'` from `T` to `U_d`. If `φ = φ'`, then `Q` and `P` have the same class in `F_d(T)`. -/
theorem Fd.mk_eq_mk_of_isCompatible [IsAffine S] (hk : 0 < k) {g : T ⟶ S}
    (Q : Quadruple g (situationAlgebra B) (k : ℤ))
    (P : Quadruple f (situationAlgebra B) (k : ℤ)) (hbase : g = f)
    (hgenQ : ⨆ b : B.grading (⊤ : S.Opens) k, nonvanishingOpen T Q.L
      (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections Q.twisting) b) = ⊤)
    (hgenP : ⨆ b : B.grading (⊤ : S.Opens) k, nonvanishingOpen T P.L
      (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections P.twisting) b) = ⊤)
    {φ φ' : T ⟶ (degreeOpen (B.grading (⊤ : S.Opens)) k).toScheme}
    {α : pullbackTwist (B.grading (⊤ : S.Opens)) φ (k : ℤ) ≅ Q.L}
    {α' : pullbackTwist (B.grading (⊤ : S.Opens)) φ' (k : ℤ) ≅ P.L}
    (hp : IsCompatible (B.grading (⊤ : S.Opens)) (veroneseSections Q.twisting) ⟨φ, α⟩)
    (hp' : IsCompatible (B.grading (⊤ : S.Opens)) (veroneseSections P.twisting) ⟨φ', α'⟩)
    (hfst : φ = φ') : Fd.mk g Q = Fd.mk f P := by
  subst hbase
  obtain rfl : φ = φ' := hfst
  exact (Fd.mk_eq_mk_iff Q P).mpr
    (Quadruple.strictlyEquivalent_of_isCompatible hk Q P hgenQ hgenP hp hp')

/-! ### The second composite, and the bijection -/

/-- The class in `F_d(T)` given by the morphism `T ⟶ U_d` of a quadruple is the class of the
quadruple. -/
theorem Quadruple.fdOfHom_classifyingHom [IsAffine S] (hk : 0 < k)
    (P : Quadruple f (situationAlgebra B) (k : ℤ)) :
    AffineTripleSections.fdOfHom B (Quadruple.classifyingHom hk B.isQuasicoherent P) hk =
      Fd.mk f P := by
  set φ := Quadruple.classifyingHom hk B.isQuasicoherent P with hφ
  set Q := AffineTripleSections.quadrupleOfHom B φ hk with hQ
  have hgenQ := Quadruple.iSup_nonvanishingOpen_psiSection_eq_top B.isQuasicoherent Q
  have hgenP := Quadruple.iSup_nonvanishingOpen_psiSection_eq_top B.isQuasicoherent P
  have hcQ := DCAG.AlgebraicGeometry.ProjTripleClassifying.isCompatible_classifyingPair
    (B.grading (⊤ : S.Opens)) hk (veroneseSections Q.twisting) hgenQ
  have hcP := DCAG.AlgebraicGeometry.ProjTripleClassifying.isCompatible_classifyingPair
    (B.grading (⊤ : S.Opens)) hk (veroneseSections P.twisting) hgenP
  have hfst : DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom
        (B.grading (⊤ : S.Opens)) hk (veroneseSections Q.twisting) hgenQ
      = DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom
        (B.grading (⊤ : S.Opens)) hk (veroneseSections P.twisting) hgenP :=
    Quadruple.classifyingHom_quadrupleOfHom hk B.isQuasicoherent φ
  have hequiv := DCAG.AlgebraicGeometry.ProjTripleMorphismConverse.sectionsEquiv_of_fst_eq
    (B.grading (⊤ : S.Opens)) hgenQ hgenP hcQ hcP hfst
  have hbase : AffineTripleSections.structureHom B
        (AffineTripleSections.pullbackUniversalSections B φ)
        (AffineTripleSections.iSup_nonvanishingOpen_pullbackUniversalSections B φ) = f :=
    ((AffineTripleSections.structureHom_veroneseSections Q.twisting hgenQ).symm.trans
      (AffineTripleSections.structureHom_eq_of_toFun_zero_eq
        (veroneseSections Q.twisting) (veroneseSections P.twisting) hgenQ hgenP
        (AffineTripleSections.toFun_zero_eq_of_sectionsEquiv hequiv))).trans
      (AffineTripleSections.structureHom_veroneseSections P.twisting hgenP)
  exact Fd.mk_eq_mk_of_isCompatible hk Q P hbase hgenQ hgenP hcQ hcP hfst

/-- The composite `F_d(T) ⟶ Mor(T, U_d) ⟶ F_d(T)` is the identity. -/
theorem Quadruple.fdOfHom_classifyingHomOfClass [IsAffine S] (hk : 0 < k)
    (ξ : Fd (situationAlgebra B) (k : ℤ) T) :
    AffineTripleSections.fdOfHom B (Quadruple.classifyingHomOfClass hk B.isQuasicoherent ξ.2) hk =
      ξ := by
  obtain ⟨g, q⟩ := ξ
  induction q using Quotient.ind with
  | _ P => exact Quadruple.fdOfHom_classifyingHom hk P

/-- Over an affine base `S`, the bijection of the set `F_d(T)` of strict equivalence classes of
quadruples, for `d ≥ 1`, with the set of morphisms from `T` to the open `U_d` of `Proj Γ(S, 𝒜)`. -/
def Quadruple.fdEquiv [IsAffine S] (hk : 0 < k) :
    Fd (situationAlgebra B) (k : ℤ) T
      ≃ (T ⟶ (degreeOpen (B.grading (⊤ : S.Opens)) k).toScheme) where
  toFun ξ := Quadruple.classifyingHomOfClass hk B.isQuasicoherent ξ.2
  invFun φ := AffineTripleSections.fdOfHom B φ hk
  left_inv ξ := Quadruple.fdOfHom_classifyingHomOfClass hk ξ
  right_inv φ := Quadruple.classifyingHomOfClass_fdOfHom hk B.isQuasicoherent φ

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

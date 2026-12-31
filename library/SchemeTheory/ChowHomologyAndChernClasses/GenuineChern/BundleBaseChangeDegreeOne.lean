/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/GenuineChern/BundleBaseChangeDegreeOne.lean
StacksFrontier/AlgebraicGeometry/Chow/GenuineChern/BundleBaseChangeTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjDegreeOne.Epi

/-!
# The base-change identification of symmetric algebras in degree one

Let `g : X' ⟶ X` be a morphism of schemes, `ℰ` a quasi-coherent module on `X` and `ℰ'` one on `X'`
with `ℰ' ≅ g^*ℰ`. In degree one the identification `g^* Sym(ℰ) ≅ Sym(ℰ')` is the given isomorphism,
and over suitable affine opens the base change of projective bundles is `Proj` of a graded ring map
which is the pullback in degree one.

## Main results

* `DCAG.ProjectiveBundle.pullback_map_schemeSymGen_comp_symmetricSituationPullbackHom_one`: in
  degree one the base-change identification of symmetric algebras is the given isomorphism
  `g^*ℰ ≅ ℰ'` followed by the degree-one generator of `Sym(ℰ')`: the pulled-back generator of
  `Sym(ℰ)` composed with it is `hE.inv ≫ gen`.
* `DCAG.ProjectiveBundle.symmetricSituationPullbackHom_one_pullbackSection`: the base-change
  identification of symmetric algebras on a pulled-back degree-one section.
* `DCAG.ProjectiveBundle.baseChangeGradedHom_of_one`: the base-change homomorphism of graded rings
  of sections on a degree-one element.
* `DCAG.ProjectiveBundle.exists_chart_baseChangeHom`: the base-change morphism is chart-wise `Proj`
  of a graded ring map that is the pullback in degree one.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.ProjectiveBundle

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  (E' : X'.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- In degree one the base-change identification of symmetric algebras is the given isomorphism
`g^*ℰ ≅ ℰ'` followed by the degree-one generator of `Sym(ℰ')`: the pulled-back generator of `Sym(ℰ)`
composed with it is `hE.inv ≫ gen`. -/
theorem pullback_map_schemeSymGen_comp_symmetricSituationPullbackHom_one :
    (Scheme.Modules.pullback g).map (Scheme.Modules.symmetricAlgebraGen X E) ≫
        (DCAG.RelativeProj.symmetricSituationPullbackHom g E E' hE).app 1 =
      hE.inv ≫ Scheme.Modules.symmetricAlgebraGen X' E' :=
  DCAG.SymmetricAlgebra.pullbackSheafifiedPieceIsoOfIso_generator g E E' hE

/-- The base-change identification of symmetric algebras on a pulled-back degree-one section. -/
theorem symmetricSituationPullbackHom_one_pullbackSection (W : X.Opens) (W' : X'.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (x : Γ(E, W)) :
    ((DCAG.RelativeProj.symmetricSituationPullbackHom g E E' hE).app 1).val.app (op W')
        (Scheme.Modules.pullbackSection g ((DCAG.SymGraded.symSituation E).algebra.piece 1) W
          W' h ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op W) x)) =
      (Scheme.Modules.symmetricAlgebraGen X' E').val.app (op W')
        (E'.val.map (homOfLE h).op
          (hE.inv.val.app (op (g ⁻¹ᵁ W))
            (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection g E W x))) := by
  set Φ := (DCAG.RelativeProj.symmetricSituationPullbackHom g E E' hE).app 1
  have hunit := (Scheme.Modules.unit_app_val_app_naturality g
    (Scheme.Modules.symmetricAlgebraGen X E) W x).symm
  have hgen := congrArg (fun φ ↦ φ.val.app (op (g ⁻¹ᵁ W))
      (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection g E W x))
    (pullback_map_schemeSymGen_comp_symmetricSituationPullbackHom_one g E E' hE)
  simp only at hgen
  have hsec : Scheme.Modules.pullbackSection g ((DCAG.SymGraded.symSituation E).algebra.piece 1)
      W W' h ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op W) x) =
      ((Scheme.Modules.pullback g).obj
          ((DCAG.SymGraded.symSituation E).algebra.piece 1)).val.map (homOfLE h).op
        (((Scheme.Modules.pullback g).map (Scheme.Modules.symmetricAlgebraGen X E)).val.app
          (op (g ⁻¹ᵁ W))
          (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection g E W x)) :=
    congrArg (fun y ↦ ((Scheme.Modules.pullback g).obj
      ((DCAG.SymGraded.symSituation E).algebra.piece 1)).val.map (homOfLE h).op y) hunit
  rw [hsec]
  refine (PresheafOfModules.naturality_apply Φ.val (homOfLE h).op _).trans ?_
  refine (congrArg _ hgen).trans ?_
  exact (PresheafOfModules.naturality_apply (Scheme.Modules.symmetricAlgebraGen X' E').val
    (homOfLE h).op _).symm

omit [E.IsQuasicoherent] [E'.IsQuasicoherent] in
/-- The transpose of a morphism `g^*ℰ ⟶ ℰ'`, read on a section: its value at `x` is the pulled-back
section of `x` carried along the morphism. -/
theorem homEquiv_val_app (φ : (Scheme.Modules.pullback g).obj E ⟶ E') (W : X.Opens)
    (x : Γ(E, W)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ φ).val.app (op W)) x =
      φ.val.app (op (g ⁻¹ᵁ W))
        (DCAG.AlgebraicGeometry.RelativeProjDegreeOne.unitSection g E W x) :=
  congrArg (fun ψ : E ⟶ (Scheme.Modules.pushforward g).obj E' ↦ ψ.val.app (op W) x)
    (Adjunction.homEquiv_unit ..)

variable (hqc : DCAG.SymGraded.IsQuasicoherentPieces E)
  (hqc' : DCAG.SymGraded.IsQuasicoherentPieces E')

/-- The base-change homomorphism of graded rings of sections on a degree-one element. -/
theorem baseChangeGradedHom_of_one (W : X.AffineZariskiSite) (W' : X'.AffineZariskiSite)
    (h : W'.toOpens ≤ g ⁻¹ᵁ W.toOpens) (x : Γ(E, W.toOpens)) :
    baseChangeGradedHom g E hqc E' hqc' hE W W' h
        (DirectSum.of ((DCAG.SymGraded.situationSheafGradedAlgebra E hqc).sectionPieces
          W.toOpens) 1 ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op W.toOpens) x)) =
      DirectSum.of ((DCAG.SymGraded.situationSheafGradedAlgebra E' hqc').sectionPieces
          W'.toOpens) 1
        ((Scheme.Modules.symmetricAlgebraGen X' E').val.app (op W'.toOpens)
          (E'.val.map (homOfLE h).op
            (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ hE.inv).val.app
              (op W.toOpens) x))) :=
  (baseChangeGradedHom_of g E hqc E' hqc' hE W W' h 1 _).trans
    (congrArg (DirectSum.of ((DCAG.SymGraded.situationSheafGradedAlgebra E' hqc').sectionPieces
      W'.toOpens) 1)
      ((symmetricSituationPullbackHom_one_pullbackSection g E E' hE W.toOpens W'.toOpens h x).trans
        (congrArg (fun y ↦ (Scheme.Modules.symmetricAlgebraGen X' E').val.app (op W'.toOpens)
          (E'.val.map (homOfLE h).op y)) (homEquiv_val_app g E E' hE.inv W.toOpens x).symm)))

end DCAG.ProjectiveBundle

namespace DCAG.ProjectiveBundle

open DCAG.SymGraded DCAG.AlgebraicGeometry.RelativeProj Opposite

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  (hqc : IsQuasicoherentPieces E) (E' : X'.Modules) [E'.IsQuasicoherent]
  (hqc' : IsQuasicoherentPieces E') (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The base-change morphism is chart-wise `Proj` of a graded ring map that is the pullback in
degree one. -/
theorem exists_chart_baseChangeHom (x' : X') :
    ∃ (U' : X'.Opens) (hU' : IsAffineOpen U') (_ : x' ∈ U') (U : X.Opens)
      (hU : IsAffineOpen U) (hUU' : U' ≤ g ⁻¹ᵁ U)
      (φ : (schemeSheafGradedAlgebra E hqc).grading U →+*ᵍ
        (schemeSheafGradedAlgebra E' hqc').grading U')
      (hφ : HomogeneousIdeal.irrelevant ((schemeSheafGradedAlgebra E' hqc').grading U') ≤
        (HomogeneousIdeal.irrelevant ((schemeSheafGradedAlgebra E hqc).grading U)).map φ),
      (relativeProj (schemeSheafGradedAlgebra E' hqc')).chart U' hU' ≫
          baseChangeHom g E hqc E' hqc' hE =
        AlgebraicGeometry.Proj.map φ hφ ≫
          (relativeProj (schemeSheafGradedAlgebra E hqc)).chart U hU ∧
      ∀ x : Γ(E, U), φ (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces U) 1
          ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op U) x)) =
        DirectSum.of ((schemeSheafGradedAlgebra E' hqc').sectionPieces U') 1
          ((Scheme.Modules.symmetricAlgebraGen X' E').val.app (op U')
            (E'.val.map (homOfLE hUU').op
              (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ hE.inv).val.app
                (op U) x))) := by
  obtain ⟨W, W', h, hx⟩ := exists_affineZariskiSite_le_preimage g x'
  exact ⟨W'.toOpens, W'.2, hx, W.toOpens, W.2, h, baseChangeGradedHom g E hqc E' hqc' hE W W' h,
    irrelevant_le_baseChangeGradedHom g E hqc E' hqc' hE W W' h,
    chart_baseChangeHom g E hqc E' hqc' hE W W' h,
    baseChangeGradedHom_of_one g E E' hE hqc hqc' W W' h⟩

end DCAG.ProjectiveBundle

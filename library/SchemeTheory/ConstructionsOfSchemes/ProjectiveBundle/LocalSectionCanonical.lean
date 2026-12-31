/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocalSectionCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocalSectionMap
public import SchemeTheory.ConstructionsOfSchemes.SymmetricDehomogenize.UnitScaling

/-!
# The local section of a projective bundle is independent of the trivialization

Let `ℱ` be a quasi-coherent sheaf on a scheme `X`, `q : ℱ ⟶ ℒ` a morphism and `V` an affine open.
Two isomorphisms of `ℒ|_V` with the structure sheaf differ by a unit on `V`, and a unit does not
change the morphism to `Proj`. Hence the section of `ℙ(ℱ)` over `V` given by `q` does not depend on
the isomorphism.

## Main results

* `DCAG.RelativeProj.exists_unit_trivializedQuotientHom`: the maps `ℱ|_V ⟶ 𝒪_V` given by two
  isomorphisms differ by a unit.
* `DCAG.RelativeProj.localSection_congr`: the section over `V` does not depend on the isomorphism.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.SymGraded

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F L : X.Modules} [F.IsQuasicoherent] (V : X.Opens) (q : F ⟶ L)

omit [F.IsQuasicoherent] in
/-- The maps `ℱ|_V ⟶ 𝒪_V` given by `q` and two isomorphisms of `ℒ|_V` with the structure sheaf
differ by a unit on `V`. -/
theorem exists_unit_trivializedQuotientHom
    (e e' : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :
    ∃ w : Γ(V.toScheme, ⊤)ˣ, trivializedQuotientHom V q e' =
      trivializedQuotientHom V q e ≫
        pushforwardUnitMulBy V.ι ((w : Γ(V.toScheme, ⊤)ˣ) : Γ(V.toScheme, ⊤)) := by
  refine ⟨unitOfUnitIso ((restrictIsoUnitOfOverIsoUnit V L e).symm ≪≫
    restrictIsoUnitOfOverIsoUnit V L e'), ?_⟩
  have hinner : ((Scheme.Modules.restrictFunctor V.ι).map q ≫
        (restrictIsoUnitOfOverIsoUnit V L e).hom) ≫
      ((restrictIsoUnitOfOverIsoUnit V L e).symm ≪≫
        restrictIsoUnitOfOverIsoUnit V L e').hom =
      (Scheme.Modules.restrictFunctor V.ι).map q ≫
        (restrictIsoUnitOfOverIsoUnit V L e').hom :=
    (Category.assoc _ _ _).trans
      (congrArg ((Scheme.Modules.restrictFunctor V.ι).map q ≫ ·)
        (Iso.hom_inv_id_assoc (restrictIsoUnitOfOverIsoUnit V L e)
          (restrictIsoUnitOfOverIsoUnit V L e').hom))
  exact (congrArg ((Scheme.Modules.restrictAdjunction V.ι).homEquiv F
        (SheafOfModules.unit V.toScheme.ringCatSheaf)) hinner.symm).trans
    (((Scheme.Modules.restrictAdjunction V.ι).homEquiv_naturality_right _ _).trans
      (congrArg (trivializedQuotientHom V q e ≫ ·)
        (congrArg (Scheme.Modules.pushforward V.ι).map
          (eq_unitMulBy ((restrictIsoUnitOfOverIsoUnit V L e).symm ≪≫
            restrictIsoUnitOfOverIsoUnit V L e').hom))))

/-- Equal homomorphisms give the same morphism to `Proj`. -/
private theorem fromOfGlobalSections_congr_fun
    {f f' : (schemeSheafGradedAlgebra F
        (isQuasicoherentPieces_of_isQuasicoherent F)).sectionRing V →+* Γ(V.toScheme, ⊤)}
    (hf : (HomogeneousIdeal.irrelevant ((schemeSheafGradedAlgebra F
      (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)).toIdeal.map f = ⊤)
    (hf' : (HomogeneousIdeal.irrelevant ((schemeSheafGradedAlgebra F
      (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)).toIdeal.map f' = ⊤)
    (h : f = f') :
    AlgebraicGeometry.Proj.fromOfGlobalSections _ f hf =
      AlgebraicGeometry.Proj.fromOfGlobalSections _ f' hf' := by
  subst h
  rfl

/-- The morphism from `V` to the chart of `ℙ(ℱ)` does not depend on the isomorphism of `ℒ|_V` with
the structure sheaf. -/
theorem localChartMap_congr
    (e e' : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
    (hq hq' : Function.Surjective (q.val.app (op V))) :
    localChartMap V q e hq = localChartMap V q e' hq' := by
  obtain ⟨w, hw⟩ := exists_unit_trivializedQuotientHom V q e e'
  have hdeh : localDehomogenize V q e' =
      DCAG.SymmetricDehomogenize.dehomogenize V.ι F
        (trivializedQuotientHom V q e ≫
          pushforwardUnitMulBy V.ι ((w : Γ(V.toScheme, ⊤)ˣ) : Γ(V.toScheme, ⊤)))
        V (preimageSelfTopRingHom V) (isQuasicoherentPieces_of_isQuasicoherent F) :=
    congrArg (fun κ ↦ DCAG.SymmetricDehomogenize.dehomogenize V.ι F κ V
      (preimageSelfTopRingHom V) (isQuasicoherentPieces_of_isQuasicoherent F)) hw
  calc localChartMap V q e hq
      = AlgebraicGeometry.Proj.fromOfGlobalSections _
          (DCAG.SymmetricDehomogenize.dehomogenize V.ι F
            (trivializedQuotientHom V q e ≫
              pushforwardUnitMulBy V.ι ((w : Γ(V.toScheme, ⊤)ˣ) : Γ(V.toScheme, ⊤)))
            V (preimageSelfTopRingHom V) (isQuasicoherentPieces_of_isQuasicoherent F))
          (hdeh ▸ map_irrelevant_localDehomogenize_eq_top V q e' hq') :=
        DCAG.SymmetricDehomogenize.fromOfGlobalSections_dehomogenize_congr_mulBy V.ι F
          (trivializedQuotientHom V q e) V (preimageSelfTopRingHom V)
          (isQuasicoherentPieces_of_isQuasicoherent F) w
          (map_irrelevant_localDehomogenize_eq_top V q e hq) _
    _ = localChartMap V q e' hq' := fromOfGlobalSections_congr_fun V _ _ hdeh.symm

/-- The section of `ℙ(ℱ)` over `V` does not depend on the isomorphism of `ℒ|_V` with the structure
sheaf. -/
theorem localSection_congr (hV : IsAffineOpen V)
    (e e' : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
    (hq hq' : Function.Surjective (q.val.app (op V))) :
    localSection V q e hV hq = localSection V q e' hV hq' :=
  congrArg (· ≫ (symGradedBundle F).chart V hV ≫ (bundlePresentationIso F).hom)
    (localChartMap_congr V q e e' hq hq')

end DCAG.RelativeProj

end

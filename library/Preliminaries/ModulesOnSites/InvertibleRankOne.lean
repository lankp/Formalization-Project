/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InvertibleRankOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence

/-!
# Locally free sheaves of modules of rank one are invertible

## Main results

* `AlgebraicGeometry.RingedSite.isInvertible_of_isFiniteLocallyFreeOfRank_one`: a sheaf of modules
  on a ringed site that is locally free of rank one is invertible.

## References

* [Stacks Project, Tag 0B8Q](https://stacks.math.columbia.edu/tag/0B8Q)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
* [Stacks Project, Tag 04ES](https://stacks.math.columbia.edu/tag/04ES)
* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace AlgebraicGeometry.RingedSite

attribute [local implicit_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf
attribute [local implicit_reducible] ORestr

/-- The unit module is the coproduct of one copy of itself. -/
private noncomputable def unitCofanFinOneColimit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} :
    IsColimit (Cofan.mk (SheafOfModules.unit R)
      (fun _ : Fin 1 => 𝟙 (SheafOfModules.unit R))) := by
  refine Cofan.IsColimit.mk _ (fun s => s.inj 0) ?_ ?_
  · intro s j
    fin_cases j
    simp
  · intro s m hm
    simpa using hm 0

/-- A coproduct of one copy of the structure sheaf is isomorphic to the structure sheaf. -/
private noncomputable def locallyFreeRankOneIso
    (X : AlgebraicGeometry.RingedSite.{u, v, w})
    (V : X.C) (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ι : ∀ _ : Fin 1,
      SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) ⟶ F.over V)
    (hι : Nonempty (IsColimit (Cofan.mk (F.over V) ι))) :
    F.over V ≅ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) := by
  let hc := unitCofanFinOneColimit (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)
  exact (hc.coconePointUniqueUpToIso (Classical.choice hι)).symm

/-- A sheaf of modules that is locally free of rank one is isomorphic to the structure sheaf on a
covering family of each object. -/
private theorem exists_cover_localUnit
    (X : AlgebraicGeometry.RingedSite.{u, v, w})
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (hL : AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank X L 1)
    (U : X.C) :
    ∃ (I : Type (max u v)) (V : I → X.C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ X.J U ∧
        ∀ i, Nonempty (L.over (V i) ≅
          SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (V i))) := by
  obtain ⟨I, V, f, hcov, hfree⟩ := hL U
  refine ⟨I, V, f, hcov, fun i => ⟨locallyFreeRankOneIso X (V i) L (hfree i).choose
    (hfree i).choose_spec⟩⟩

/-- The evaluation `L ⊗ Hom(L, O) ⟶ O` of presheaves of modules. -/
private noncomputable def dualEvaluation
    (X : AlgebraicGeometry.RingedSite.{u, v, max u v w})
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    L.val ⊗ internalHom X.O.obj L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val ⟶
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val := by
  let D := internalHom X.O.obj L.val
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val
  refine PresheafOfModules.Hom.mk (fun U =>
    ModuleCat.MonoidalCategory.tensorLift
      (fun (x : L.val.obj U) a =>
        (a.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x)
      (by intros; exact map_add _ _ _)
      (by intro c x a; exact map_smul _ _ _)
      (by intros; rfl)
      (by
        intro r x a
        change (show (DCAG.ringPresheaf X.O.obj).obj U from (X.O.obj.map (𝟙 U.unop).op).hom r) *
          (show (DCAG.ringPresheaf X.O.obj).obj U from
            (a.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x) =
          (show (DCAG.ringPresheaf X.O.obj).obj U from r) *
            (show (DCAG.ringPresheaf X.O.obj).obj U from
              (a.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x)
        simp)) ?_
  intro U V f
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x a
  change (a.app (Opposite.op (Over.mk (𝟙 V.unop ≫ f.unop)))).hom
    (L.val.map f x) =
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val.map f
      ((a.app (Opposite.op (Over.mk (𝟙 U.unop)))).hom x)
  rw [Category.id_comp]
  exact PresheafOfModules.naturality_apply a
    (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 U.unop)).op x

/-- Two morphisms from the unit presheaf of modules are equal if they agree on `1` over a terminal
object. -/
private theorem unitHom_ext_of_isTerminal
    {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}
    {M : PresheafOfModules.{w} R} {U : C} (hU : IsTerminal U)
    (f g : PresheafOfModules.unit R ⟶ M)
    (h : f.app (Opposite.op U) (1 : R.obj (Opposite.op U)) =
      g.app (Opposite.op U) (1 : R.obj (Opposite.op U))) : f = g := by
  apply M.unitHomEquiv.injective
  apply Subtype.ext
  funext V
  have hf := (M.unitHomEquiv f).property (hU.from V.unop).op
  have hg := (M.unitHomEquiv g).property (hU.from V.unop).op
  exact hf.symm.trans ((congrArg _ h).trans hg)

/-- If `L` is isomorphic to `O` over `U`, then the sections of `Hom(L, O)` over `U` are `O(U)`. -/
private noncomputable def localDualEquiv
    (X : AlgebraicGeometry.RingedSite.{u, v, w})
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (U : X.C)
    (e : L.over U ≅ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) :
    (internalHom X.O.obj L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val).obj (Opposite.op U)
      ≃ₗ[(DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)] (DCAG.ringPresheaf X.O.obj).obj
          (Opposite.op U) := by
  let T : (Over U)ᵒᵖ := Opposite.op (Over.mk (𝟙 U))
  let φ : (internalHom X.O.obj L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val).obj (Opposite.op U)
      →ₗ[(DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)] (DCAG.ringPresheaf X.O.obj).obj
          (Opposite.op U) :=
    { toFun a := a.app T (e.inv.val.app T (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)))
      map_add' := by intros; rfl
      map_smul' r a := congrArg (fun z : X.O.obj.obj (Opposite.op U) ↦
          z * (show X.O.obj.obj (Opposite.op U) from
            a.app T (e.inv.val.app T (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)))))
        (ConcreteCategory.congr_hom (X.O.obj.map_id (Opposite.op U)) r) }
  refine LinearEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun r ↦ ?_⟩
  · have : IsIso e.inv.val := (SheafOfModules.forget _).map_isIso e.inv
    exact (cancel_epi e.inv.val).mp <|
      unitHom_ext_of_isTerminal (Over.mkIdTerminal (X := U)) _ _ hab
  · refine ⟨smulHom X.O.obj L.val
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val U r e.hom.val, ?_⟩
    have he : e.hom.val.app T
        (e.inv.val.app T (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U))) =
        (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)) :=
      ConcreteCategory.congr_hom (congrArg
          (fun f : SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) ⟶
            SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) => f.val.app T)
          e.inv_hom_id) (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U))
    change (show (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) from
      (X.O.obj.map (𝟙 U).op).hom r) *
      (show (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) from e.hom.val.app T (e.inv.val.app T
        (1 : (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)))) = r
    rw [he]
    simp

/-- If `L` is isomorphic to `O` over `U`, then the evaluation `L ⊗ Hom(L, O) ⟶ O` is bijective over
`U`. -/
private theorem dualEvaluation_bijective
    (X : AlgebraicGeometry.RingedSite.{u, v, max u v w})
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (U : X.C)
    (e : L.over U ≅ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) :
    Function.Bijective ((dualEvaluation X L).app (Opposite.op U)) := by
  let T : (Over U)ᵒᵖ := Opposite.op (Over.mk (𝟙 U))
  let eL : (L.val.obj (Opposite.op U)) ≃ₗ[(DCAG.ringPresheaf X.O.obj).obj (Opposite.op U)]
      (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) :=
    ((SheafOfModules.evaluation ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) T).mapIso
      e).toLinearEquiv
  let eD := localDualEquiv X L U e
  let E := (TensorProduct.congr eL eD).trans (TensorProduct.lid _ _)
  have h : ((dualEvaluation X L).app (Opposite.op U)).hom = E.toLinearMap := by
    apply TensorProduct.ext
    ext x a
    change a.app T x =
      (show (DCAG.ringPresheaf X.O.obj).obj (Opposite.op U) from eL x) * eD a
    have hx : x = eL x • eL.symm 1 := by
      rw [← map_smul]
      simp
    exact (congrArg (a.app T) hx).trans (map_smul _ _ _)
  change Function.Bijective ((dualEvaluation X L).app (Opposite.op U)).hom
  rw [h]
  exact E.bijective

noncomputable local instance (X : AlgebraicGeometry.RingedSite.{u, v, max u v w}) :
    HasSheafify X.J AddCommGrpCat.{max u v w} := by
  let : EssentiallySmall.{max u v w} X.C := essentiallySmallSelf X.C
  let : SmallCategory (SmallModel.{max u v w} X.C) := smallCategorySmallModel X.C
  let K : GrothendieckTopology (SmallModel.{max u v w} X.C) :=
    (equivSmallModel.{max u v w} X.C).inverse.inducedTopology X.J
  have : HasSheafify K AddCommGrpCat.{max u v w} := inferInstance
  exact hasSheafifyEssentiallySmallSite.{v, max u v w, u, (max u v w)+1, max u v w}
    X.J AddCommGrpCat.{max u v w}

local instance (X : AlgebraicGeometry.RingedSite.{u, v, max u v w}) :
    X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w} := by
  let : EssentiallySmall.{max u v w} X.C := essentiallySmallSelf X.C
  let : SmallCategory (SmallModel.{max u v w} X.C) := smallCategorySmallModel X.C
  let K : GrothendieckTopology (SmallModel.{max u v w} X.C) :=
    (equivSmallModel.{max u v w} X.C).inverse.inducedTopology X.J
  have : K.WEqualsLocallyBijective AddCommGrpCat.{max u v w} := inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v,
    max u v w, u, (max u v w)+1, max u v w, max u v w, max u v w} X.J

/-- The sheafification of a morphism that is bijective on the members of a covering family of each
object is an isomorphism. -/
private theorem isIso_sheafify_of_cover_bijective
    (X : AlgebraicGeometry.RingedSite.{u, v, max u v w})
    {M N : PresheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj}
    (φ : M ⟶ N)
    (h : ∀ U : X.C, ∃ (I : Type (max u v)) (V : I → X.C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ X.J U ∧
        ∀ i, Function.Bijective (φ.app (Opposite.op (V i)))) :
    IsIso ((DCAG.SheafOfModules.Tensor.sheafification X.O).map φ) := by
  let ψ := (PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj).map φ
  have hw : X.J.W ψ := by
    apply (X.J.W_iff_isLocallyBijective ψ).mpr
    constructor
    · constructor
      intro U x y hxy
      obtain ⟨I, V, f, hf, hi⟩ := h U.unop
      apply X.J.superset_covering _ hf
      apply (Sieve.generate_le_iff _ _).mpr
      rintro W g ⟨i⟩
      apply (hi i).injective
      change (φ.app (Opposite.op (V i))).hom (M.map (f i).op x) =
        (φ.app (Opposite.op (V i))).hom (M.map (f i).op y)
      exact (PresheafOfModules.naturality_apply φ (f i).op x).trans
        ((congrArg (N.map (f i).op) hxy).trans
          (PresheafOfModules.naturality_apply φ (f i).op y).symm)
    · constructor
      intro U x
      obtain ⟨I, V, f, hf, hi⟩ := h U
      apply X.J.superset_covering _ hf
      apply (Sieve.generate_le_iff _ _).mpr
      rintro W g ⟨i⟩
      exact (hi i).surjective _
  rw [DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff]
  change (MorphismProperty.isomorphisms _).inverseImage
    (PresheafOfModules.sheafification.{max u v w}
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)) φ
  rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms.{max u v w,
    max u v w, v, u} (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)]
  exact hw

/-- A sheaf of modules on a ringed site that is locally free of rank one is invertible. -/
@[stacks 0B8Q "locally free of rank one implies invertible"]
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one
    (X : AlgebraicGeometry.RingedSite.{u, v, max u v w})
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (hL : AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank X L 1) :
    DCAG.SheafOfModules.IsInvertible X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property L := by
  let D : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
    ⟨internalHom X.O.obj L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).val,
      internalHom_isSheaf _ _ _
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).isSheaf⟩
  let φ := dualEvaluation X L
  have hφ : IsIso ((DCAG.SheafOfModules.Tensor.sheafification X.O).map φ) := by
    apply isIso_sheafify_of_cover_bijective X
    intro U
    obtain ⟨I, V, f, hf, hi⟩ := exists_cover_localUnit X L hL U
    exact ⟨I, V, f, hf, fun i => dualEvaluation_bijective X L (V i)
      (Classical.choice (hi i))⟩
  apply (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := X.O.obj) (hO := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property) L).mpr
  exact ⟨D, ⟨@asIso _ _ _ _ _ hφ ≪≫
    (DCAG.SheafOfModules.Tensor.sheafification X.O).mapIso
      ((DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso X.O).app
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).symm ≪≫
    (asIso (DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).counit).app
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))⟩⟩

end AlgebraicGeometry.RingedSite

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/BivariantLemmas/VirtualNormalBundleBaseChange.lean
StacksFrontier/AlgebraicGeometry/Chow/BivariantLemmas/DualBaseChangeCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.EvaluationZero
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.DeRhamCohomology.DeRham.PullbackUnitTensorExtensionality
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.Varieties.ComponentDegrees.Rank

/-!
# The dual of a module and pullback

Let `g : X ⟶ Y` be a morphism of schemes and `M` a module on `Y`. The pullback of the evaluation
pairing of `M` gives a morphism `g^*(M^∨) ⟶ (g^*M)^∨`, which is an isomorphism when `M` is finite
locally free.

## Main definitions

* `DCAG.Chow.pullbackTensorIso`: for a morphism of schemes: pulling back a tensor product of modules
  is the tensor product of the pullbacks, `g^*(A ⊗ B) ≅ g^*A ⊗ g^*B`.
* `DCAG.Chow.pullbackEvaluation`: the pairing `g^*(M^∨) ⊗ g^*M ⟶ 𝒪_X` obtained by pulling back the
  evaluation pairing of `M` through `g^*(M^∨ ⊗ M) ≅ g^*(M^∨) ⊗ g^*M` and the identification
  `g^* 𝒪_Y ≅ 𝒪_X`.
* `DCAG.Chow.pullbackDualMap`: `g^*(M^∨) ⟶ (g^*M)^∨`: the morphism that corresponds, under the
  adjunction `DCAG.SheafOfModules.tensorHomEquiv` of tensor product and internal Hom, to the
  pulled-back evaluation pairing `g^*(M^∨) ⊗ g^*M ⟶ 𝒪_X`.

## Main results

* `DCAG.Chow.isFiniteLocallyFree_pullback`: the pullback of a finite locally free module along a
  morphism of schemes is finite locally free.
* `DCAG.Chow.pullbackDualMap_eval`: the dual base-change map is characterised by currying: the
  functional it attaches to a local section of `g^*(M^∨)` evaluates on a local section of `g^*M`
  through the pulled-back evaluation pairing.
* `DCAG.Chow.pullbackDualMap_dualStalkEquiv_germ`: the dual base-change map, read through the
  description of the stalk of a dual as the dual of the stalk ([Stacks, Tag 01CP]): on the germs of
  the canonical images of a local functional and a local section it is the map of local rings
  applied to the germ of the value.
* `DCAG.Chow.pullbackDualMap_isIso`: `g^*(M^∨) ≅ (g^*M)^∨`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CN](https://stacks.math.columbia.edu/tag/01CN)
* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.AlgebraicGeometry.ReflexiveModules
  DCAG.SheafOfModules.SheafHomStalk Opposite RingedSpaceModuleAdjunction TopologicalSpace
open scoped TensorProduct
open DCAG.SheafOfModules.TensorStalkRingedSpace (tensorSheafMap_app_toTensorSheafSection)

namespace DCAG.Chow

variable {X Y : Scheme.{u}}

/-- The image in `A ⊗_{𝒪_X} B` of a pure tensor of local sections over an open `U`: the
sheafification unit of the sectionwise tensor product, evaluated at `U`. -/
abbrev tensorSheafPure (X : Scheme.{u}) (A B : X.Modules) (U : X.Opens) :=
  DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace A B (op U)

/-- The evaluation pairing `M^∨ ⊗_{𝒪_X} M ⟶ 𝒪_X` of a module on a scheme with its dual. -/
abbrev dualEvaluationMap (X : Scheme.{u}) (M : X.Modules) :=
  DCAG.SheafOfModules.evaluation X.sheaf.obj (structureSheafRing X.toRingedSpace).property M

/-- The evaluation pairing sends the pure tensor `s ⊗ m` of a local functional and a local section
to the value `s(m)`. -/
theorem evaluation_tmul (X : Scheme.{u}) (M : X.Modules) (U : X.Opens)
    (s : (dualSheaf M).val.obj (op U)) (m : M.val.obj (op U)) :
    (dualEvaluationMap X M).val.app (op U)
        (tensorSheafPure X (dualSheaf M) M U (s ⊗ₜ[X.presheaf.obj (op U)] m)) =
      (s.app (op (Over.mk (𝟙 U)))).hom m :=
  congrArg (fun q ↦ q.app (op U)
    (s ⊗ₜ[(ringPresheaf
      X.sheaf.obj).obj (op U)] m))
    (DCAG.SheafOfModules.Tensor.sheafificationAdjunction_unit_comp_homEquiv_symm
      (R := ⟨X.presheaf, X.IsSheaf⟩)
      (M := PresheafOfModules.tensorObj (O := X.sheaf.obj) (dualSheaf M).val M.val)
      (N := SheafOfModules.unit X.ringCatSheaf)
      (DCAG.SheafOfModules.evaluationPresheaf X.sheaf.obj
        (structureSheafRing X.toRingedSpace).property M))

/-- For a morphism of schemes: pulling back a tensor product of modules is the tensor product of the
pullbacks, `g^*(A ⊗ B) ≅ g^*A ⊗ g^*B`. -/
def pullbackTensorIso (g : X ⟶ Y) (A B : Y.Modules) :
    (modulePullback g.toLRSHom.toShHom).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (A)).obj (B))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
            (((modulePullback g.toLRSHom.toShHom).obj A))).obj
        (((modulePullback g.toLRSHom.toShHom).obj B))) :=
  @asIso _ _ _ _ (DCAG.RingedSpace.comparison g.toLRSHom.toShHom A B)
    (DCAG.RingedSpace.comparison_isIso g.toLRSHom.toShHom A B)

/-- The pairing `g^*(M^∨) ⊗ g^*M ⟶ 𝒪_X` obtained by pulling back the evaluation pairing of `M`
through `g^*(M^∨ ⊗ M) ≅ g^*(M^∨) ⊗ g^*M` and the identification `g^* 𝒪_Y ≅ 𝒪_X`. -/
abbrev pullbackEvaluation (g : X ⟶ Y) (M : Y.Modules) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((modulePullback g.toLRSHom.toShHom).obj (dualSheaf M)))).obj
      (((modulePullback g.toLRSHom.toShHom).obj M))) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  (pullbackTensorIso g (dualSheaf M) M).inv ≫
    (modulePullback g.toLRSHom.toShHom).map (dualEvaluationMap Y M) ≫
      SheafOfModules.pullbackObjUnitToUnit (structureSheafHom g.toLRSHom.toShHom)

/-- Precomposing `DCAG.Chow.pullbackEvaluation` with the comparison `g^*(M^∨ ⊗ M) ⟶ g^*(M^∨) ⊗ g^*M`
returns the pulled-back evaluation pairing followed by `g^* 𝒪_Y ⟶ 𝒪_X`. -/
theorem comparison_comp_pullbackEvaluation (g : X ⟶ Y) (M : Y.Modules) :
    DCAG.RingedSpace.comparison g.toLRSHom.toShHom (dualSheaf M) M ≫
      pullbackEvaluation g M =
      (modulePullback g.toLRSHom.toShHom).map (dualEvaluationMap Y M) ≫
        SheafOfModules.pullbackObjUnitToUnit (structureSheafHom g.toLRSHom.toShHom) :=
  Iso.hom_inv_id_assoc (pullbackTensorIso g (dualSheaf M) M) _

/-- `g^*(M^∨) ⟶ (g^*M)^∨`: the morphism that corresponds, under the adjunction
`DCAG.SheafOfModules.tensorHomEquiv` of tensor product and internal Hom, to the pulled-back
evaluation pairing `g^*(M^∨) ⊗ g^*M ⟶ 𝒪_X`. -/
def pullbackDualMap (g : X ⟶ Y) (M : Y.Modules) :
    (modulePullback g.toLRSHom.toShHom).obj (dualSheaf M) ⟶
      dualSheaf ((modulePullback g.toLRSHom.toShHom).obj M) :=
  DCAG.SheafOfModules.tensorHomEquiv X.toRingedSpace _ _ _ (pullbackEvaluation g M)

/-- The dual base-change map is characterised by currying: the functional it attaches to a local
section of `g^*(M^∨)` evaluates on a local section of `g^*M` through the pulled-back evaluation
pairing. -/
theorem pullbackDualMap_eval (g : X ⟶ Y) (M : Y.Modules) (W : X.Opens)
    (a : ((modulePullback g.toLRSHom.toShHom).obj (dualSheaf M)).val.obj (op W))
    (b : ((modulePullback g.toLRSHom.toShHom).obj M).val.obj (op W)) :
    (((pullbackDualMap g M).val.app (op W) a).app (op (Over.mk (𝟙 W)))).hom b =
      (pullbackEvaluation g M).val.app (op W) (tensorSheafPure X _ _ W
        (a ⊗ₜ[X.presheaf.obj (op W)] b)) :=
  DCAG.SheafOfModules.tensorHomEquiv_isTensorCurry X.toRingedSpace
    (pullbackEvaluation g M) W a b

/-- The comparison `g^*(A ⊗ B) ⟶ g^*A ⊗ g^*B` ([Stacks, Tag 01CD]) carries the pullback of a pure
tensor of local sections to the pure tensor of their pullbacks. -/
theorem comparison_tensorSheafPure (g : X ⟶ Y) (A B : Y.Modules) (U : Y.Opens)
    (a : A.val.obj (op U)) (b : B.val.obj (op U)) :
    (DCAG.RingedSpace.comparison g.toLRSHom.toShHom A B).val.app (op (g ⁻¹ᵁ U))
        (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
          ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (A)).obj
              (B)))).val.app (op U)
          (tensorSheafPure Y A B U (a ⊗ₜ[Y.presheaf.obj (op U)] b))) =
      tensorSheafPure X ((modulePullback g.toLRSHom.toShHom).obj A)
          ((modulePullback g.toLRSHom.toShHom).obj B) (g ⁻¹ᵁ U)
        (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app A).val.app (op U) a
          ⊗ₜ[X.presheaf.obj (op (g ⁻¹ᵁ U))]
          ((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app B).val.app
            (op U) b) :=
  DCAG.RingedSpace.comparison_pullbackUnit_unit_tmul g.toLRSHom.toShHom A B (op U) a b

/-- A composite of morphisms of modules acts on local sections by composing the actions. -/
theorem comp_val_app {S : Scheme.{u}} {A B C : S.Modules} (a : A ⟶ B) (b : B ⟶ C)
    (U : S.Opens) (x : A.val.obj (op U)) :
    (a ≫ b).val.app (op U) x = b.val.app (op U) (a.val.app (op U) x) := rfl

/-- An equation `a ≫ b = c ≫ d` of morphisms of modules holds sectionwise. -/
private theorem comp_val_app_congr {S : Scheme.{u}} {A B C D : S.Modules} {a : A ⟶ B}
    {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} (h : a ≫ b = c ≫ d) (U : S.Opens)
    (x : A.val.obj (op U)) :
    b.val.app (op U) (a.val.app (op U) x) = d.val.app (op U) (c.val.app (op U) x) :=
  congrArg (fun t ↦ t.val.app (op U) x) h

/-- The pushforward of a morphism of modules acts on sections over `U` as the morphism itself acts
on sections over `g^{-1}U`. -/
theorem pushforward_map_val_app (g : X ⟶ Y) {A B : X.Modules} (c : A ⟶ B)
    (U : Y.Opens) (y : ((modulePushforward g.toLRSHom.toShHom).obj A).val.obj (op U)) :
    ((modulePushforward g.toLRSHom.toShHom).map c).val.app (op U) y =
      c.val.app (op (g ⁻¹ᵁ U)) y := rfl

/-- Sectionwise form of `DCAG.Chow.comparison_comp_pullbackEvaluation`. -/
theorem pullbackEvaluation_comparison_app (g : X ⟶ Y) (M : Y.Modules) (W : X.Opens)
    (w : ((modulePullback g.toLRSHom.toShHom).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj ((dualSheaf M))).obj
          (M)))).val.obj (op W)) :
    (pullbackEvaluation g M).val.app (op W)
        ((DCAG.RingedSpace.comparison g.toLRSHom.toShHom (dualSheaf M) M).val.app (op W) w) =
      (SheafOfModules.pullbackObjUnitToUnit
          (structureSheafHom g.toLRSHom.toShHom)).val.app (op W)
        (((modulePullback g.toLRSHom.toShHom).map (dualEvaluationMap Y M)).val.app (op W) w) :=
  comp_val_app_congr (comparison_comp_pullbackEvaluation g M) W w

/-- Naturality of the unit of `g^* ⊣ g_*` on local sections: the pullback of a morphism commutes
with the canonical map from sections of a module to sections of its pullback. -/
theorem pullback_map_unit_app (g : X ⟶ Y) {A B : Y.Modules} (c : A ⟶ B)
    (U : Y.Opens) (z : A.val.obj (op U)) :
    ((modulePullback g.toLRSHom.toShHom).map c).val.app (op (g ⁻¹ᵁ U))
        (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
          A).val.app (op U) z) =
      ((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
        B).val.app (op U) (c.val.app (op U) z) :=
  (pushforward_map_val_app g ((modulePullback g.toLRSHom.toShHom).map c) U _).symm.trans
    (comp_val_app_congr
      ((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.naturality c) U z).symm

/-- The identification `g^* 𝒪_Y ⟶ 𝒪_X` takes the canonical image of a local function on `Y` to its
pullback along `g`. -/
theorem pullbackObjUnitToUnit_unit_app (g : X ⟶ Y) (U : Y.Opens)
    (r : (SheafOfModules.unit Y.ringCatSheaf).val.obj (op U)) :
    (SheafOfModules.pullbackObjUnitToUnit
          (structureSheafHom g.toLRSHom.toShHom)).val.app (op (g ⁻¹ᵁ U))
        (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
          (SheafOfModules.unit Y.ringCatSheaf)).val.app (op U) r) =
      (g.app U).hom r :=
  (comp_val_app _ _ U r).symm.trans
    (congrArg (fun t ↦ t.val.app (op U) r)
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        (structureSheafHom g.toLRSHom.toShHom)))

/-- The pulled-back evaluation pairing, on the pure tensor of the canonical images of a local
functional `s` on `M` and a local section `m`, is the pullback of the function `s(m)`. -/
theorem pullbackEvaluation_unit_tmul (g : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (s : (dualSheaf M).val.obj (op U)) (m : M.val.obj (op U)) :
    (pullbackEvaluation g M).val.app (op (g ⁻¹ᵁ U))
      (tensorSheafPure X ((modulePullback g.toLRSHom.toShHom).obj (dualSheaf M))
          ((modulePullback g.toLRSHom.toShHom).obj M) (g ⁻¹ᵁ U)
        (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
            (dualSheaf M)).val.app (op U) s ⊗ₜ[X.presheaf.obj (op (g ⁻¹ᵁ U))]
          ((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app M).val.app
            (op U) m)) =
      (g.app U).hom ((s.app (op (Over.mk (𝟙 U)))).hom m) :=
  (congrArg (fun t ↦ (pullbackEvaluation g M).val.app (op (g ⁻¹ᵁ U)) t)
      (comparison_tensorSheafPure g (dualSheaf M) M U s m)).symm.trans
    ((pullbackEvaluation_comparison_app g M (g ⁻¹ᵁ U) _).trans
      ((congrArg (fun t ↦ (SheafOfModules.pullbackObjUnitToUnit
            (structureSheafHom g.toLRSHom.toShHom)).val.app (op (g ⁻¹ᵁ U)) t)
          (pullback_map_unit_app g (dualEvaluationMap Y M) U _)).trans
        ((pullbackObjUnitToUnit_unit_app g U _).trans
          (congrArg (fun t ↦ (g.app U).hom t) (evaluation_tmul Y M U s m)))))

/-- A finite locally free module on a scheme is of finite presentation. -/
theorem isFinitePresentation_of_isFiniteLocallyFree {S : Scheme.{u}} (M : S.Modules)
    (h : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M) :
    M.IsFinitePresentation := by
  obtain ⟨q, hq, hfin⟩ := h.exists_isFiniteLocallyFreeData
  have hqc : M.IsQuasicoherent := q.quasiCoherentData.isQuasicoherent
  have h01 := ((DCAG.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae M).out 4 1).mp h
  exact h01.2

/-- The pullback of a finite locally free sheaf of modules along a morphism of sites coming from a
continuous map of spaces is finite locally free: the local free presentations transport with the
same finite index types. -/
@[ega "III 7.7.9" "partial"]
theorem isFiniteLocallyFree_pullbackData {T T' : TopCat.{u}} (f : T ⟶ T')
    {S : Sheaf (Opens.grothendieckTopology T') RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (M : SheafOfModules.{u} S)
    (h : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((SheafOfModules.pullback φ).obj M) := by
  obtain ⟨q, hq, hfin⟩ := h.exists_isFiniteLocallyFreeData
  choose G hG eUnit eM using fun i ↦
    DCAG.AlgebraicGeometry.ComponentDegrees.exists_pullbackOver f φ M (q.X i)
  refine { exists_isFiniteLocallyFreeData := ⟨{
      I := q.I
      X := fun i ↦ (Opens.map f).obj (q.X i)
      coversTop := (Opens.coversTop_iff _ _).2
        (((Opens.coversTop_iff _ _).1 q.coversTop).comap f.hom)
      generators := fun i ↦
        ((q.generators i).map (G i) (eUnit i).some).ofEpi (eM i).some.hom }, ?_, ?_⟩ }
  · constructor
    intro i
    have h0 : IsIso (q.generators i).π := hq.isIso i
    have h2 : IsIso (((q.generators i).map (G i) (eUnit i).some).π ≫ (eM i).some.hom) :=
      inferInstance
    exact Eq.mpr (congrArg IsIso (SheafOfModules.GeneratingSections.ofEpi_π
      ((q.generators i).map (G i) (eUnit i).some) (eM i).some.hom)) h2
  · constructor
    intro i
    have : (q.generators i).IsFiniteType := hfin.isFiniteType i
    infer_instance

/-- The pullback of a finite locally free module along a morphism of schemes is finite locally
free. -/
theorem isFiniteLocallyFree_pullback (g : X ⟶ Y) (M : Y.Modules)
    (h : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((modulePullback g.toLRSHom.toShHom).obj M) :=
  isFiniteLocallyFree_pullbackData _ (structureSheafHom g.toLRSHom.toShHom) M h

/-- Linear algebra behind the dual base-change isomorphism: for `V` finite free over `R` and `S` an
`R`-algebra, a map from a model of `S ⊗_R V^*` to the `S`-dual of a model of `S ⊗_R V` which is
evaluation on pure tensors is bijective. -/
theorem bijective_of_dual_baseChange
    {R S V W D : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module S W] [AddCommGroup D] [Module S D]
    (eV : W ≃ₗ[S] S ⊗[R] V) (eD : D ≃ₗ[S] S ⊗[R] Module.Dual R V)
    (k : D →ₗ[S] Module.Dual S W)
    (h : ∀ (l : Module.Dual R V) (v : V),
      k (eD.symm (1 ⊗ₜ[R] l)) (eV.symm (1 ⊗ₜ[R] v)) = algebraMap R S (l v)) :
    Function.Bijective k := by
  let e : D ≃ₗ[S] Module.Dual S W := eD ≪≫ₗ
    (TensorProduct.isBaseChange R V S).toDualBaseChange ≪≫ₗ Module.Dual.congr eV.symm
  have hh : k.comp eD.symm.toLinearMap = e.toLinearMap.comp eD.symm.toLinearMap := by
    apply (TensorProduct.isBaseChange R (Module.Dual R V) S).algHom_ext
    intro l
    have hh' : (k (eD.symm (1 ⊗ₜ[R] l))).comp eV.symm.toLinearMap =
        (e (eD.symm (1 ⊗ₜ[R] l))).comp eV.symm.toLinearMap := by
      apply (TensorProduct.isBaseChange R V S).algHom_ext
      intro v
      simpa [e, Module.Dual.congr, LinearEquiv.congrLeft] using (h l v).trans
        ((TensorProduct.isBaseChange R V S).toDualBaseChange_tmul (1 : S) l v |>.trans
          (one_mul _)).symm
    exact LinearMap.ext fun w ↦ by
      obtain ⟨v, rfl⟩ := eV.symm.surjective w
      exact LinearMap.congr_fun hh' v
  have hk : k = e.toLinearMap := LinearMap.ext fun d ↦ by
    obtain ⟨t, rfl⟩ := eD.symm.surjective d
    exact LinearMap.congr_fun hh t
  exact hk ▸ e.bijective

/-- The dual base-change map, read through the stalk description of a dual of [Stacks Project, Tag
01CP]: on the germs of the canonical images of a local functional and a local section it is the map
of local rings applied to the germ of the value. -/
theorem pullbackDualMap_dualStalkEquiv_germ (g : X ⟶ Y) (M : Y.Modules)
    [M.IsFinitePresentation]
    (hPfp : _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
      ((modulePullback g.toLRSHom.toShHom).obj M))
    (x : X) (V : Y.Opens) (hxV : (g.toLRSHom.toShHom).hom.base x ∈ V)
    (sV : (dualSheaf M).val.obj (op V)) (t : M.val.obj (op V)) :
    @dualStalkEquiv X ((modulePullback g.toLRSHom.toShHom).obj M) hPfp x
        (stalkHom (pullbackDualMap g M) x
          (germAt (Rc := X.sheaf)
            ((modulePullback g.toLRSHom.toShHom).obj (dualSheaf M)) (g ⁻¹ᵁ V) x hxV
            (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
              (dualSheaf M)).val.app (op V) sV)))
        (germAt (Rc := X.sheaf)
          ((modulePullback g.toLRSHom.toShHom).obj M) (g ⁻¹ᵁ V) x hxV
          (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app M).val.app
            (op V) t))
      = g.stalkMap x (dualStalkEquiv M ((g.toLRSHom.toShHom).hom.base x)
          (germAt (Rc := Y.sheaf) (dualSheaf M) V ((g.toLRSHom.toShHom).hom.base x) hxV sV)
          (germAt (Rc := Y.sheaf) M V ((g.toLRSHom.toShHom).hom.base x) hxV t)) := by
  have h1 := stalkHom_germAt (pullbackDualMap g M) x (g ⁻¹ᵁ V) hxV
    (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
      (dualSheaf M)).val.app (op V) sV)
  have h2 := @dualStalkEquiv_germAt X ((modulePullback g.toLRSHom.toShHom).obj M) hPfp x
    (g ⁻¹ᵁ V) hxV
    (Scheme.Modules.Hom.app (pullbackDualMap g M) (g ⁻¹ᵁ V)
      (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
        (dualSheaf M)).val.app (op V) sV))
    (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app M).val.app (op V) t)
  have h3 := dualStalkEquiv_germAt M ((g.toLRSHom.toShHom).hom.base x) V hxV sV t
  have h4 := Scheme.Hom.germ_stalkMap_apply g V x hxV
    (DCAG.AlgebraicGeometry.ReflexiveModules.evalAt M sV t)
  have h5 := (pullbackDualMap_eval g M (g ⁻¹ᵁ V)
      (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app
        (dualSheaf M)).val.app (op V) sV)
      (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app M).val.app
        (op V) t)).trans (pullbackEvaluation_unit_tmul g M V sV t)
  refine (congrArg (fun z ↦ @dualStalkEquiv X _ hPfp x z
    (germAt (Rc := X.sheaf) ((modulePullback g.toLRSHom.toShHom).obj M) (g ⁻¹ᵁ V) x hxV
      (((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app M).val.app
        (op V) t))) h1).trans ?_
  refine h2.trans ?_
  refine (congrArg (fun z ↦
    DCAG.AlgebraicGeometry.ReflexiveModules.ringGermAt X (g ⁻¹ᵁ V) x hxV z) h5).trans ?_
  exact h4.symm.trans (congrArg (fun z ↦ g.stalkMap x z) h3.symm)

/-- The stalk of a module on a scheme, as a module over the local ring. -/
local instance stalkModule {S : Scheme.{u}} (N : S.Modules) (s : S) :
    Module (S.presheaf.stalk s) ↑(TopCat.Presheaf.stalk N.val.presheaf s) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := S.presheaf) N.val s

/-- The local ring at `x`, as an algebra over the local ring at `g x`. -/
local instance stalkAlgebra (g : X ⟶ Y) (x : X) :
    Algebra (Y.presheaf.stalk ((g.toLRSHom.toShHom).hom.base x)) (X.presheaf.stalk x) :=
  ((g.toLRSHom.toShHom).hom.stalkMap x).hom.toAlgebra

/-- The stalks of `g^*M` and `g^*(M^∨)` at `x` are base changes of the stalk of `M` and of its dual,
and in these terms the dual base-change map is the evaluation. -/
private theorem exists_stalkEquiv_pullbackDualMap (g : X ⟶ Y) (M : Y.Modules)
    [M.IsFinitePresentation]
    (hPfp : _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
      ((modulePullback g.toLRSHom.toShHom).obj M)) (x : X) :
    ∃ (eM : ↑(TopCat.Presheaf.stalk ((modulePullback g.toLRSHom.toShHom).obj M).val.presheaf x)
          ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x
            ⊗[Y.presheaf.stalk ((g.toLRSHom.toShHom).hom.base x)]
              ↑(TopCat.Presheaf.stalk M.val.presheaf ((g.toLRSHom.toShHom).hom.base x)))
        (e : ↑(TopCat.Presheaf.stalk
            ((modulePullback g.toLRSHom.toShHom).obj (dualSheaf M)).val.presheaf x)
          ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x
            ⊗[Y.presheaf.stalk ((g.toLRSHom.toShHom).hom.base x)]
              Module.Dual (Y.presheaf.stalk ((g.toLRSHom.toShHom).hom.base x))
                ↑(TopCat.Presheaf.stalk M.val.presheaf ((g.toLRSHom.toShHom).hom.base x))),
      ∀ l v, @dualStalkEquiv X ((modulePullback g.toLRSHom.toShHom).obj M) hPfp x
          (stalkHom (pullbackDualMap g M) x (e.symm (1 ⊗ₜ l))) (eM.symm (1 ⊗ₜ v)) =
        algebraMap (Y.presheaf.stalk ((g.toLRSHom.toShHom).hom.base x))
          (X.presheaf.stalk x) (l v) := by
  obtain ⟨eM, heM⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    g.toLRSHom.toShHom M x
  obtain ⟨eD, heD⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    g.toLRSHom.toShHom (dualSheaf M) x
  let a := dualStalkEquiv M ((g.toLRSHom.toShHom).hom.base x)
  let aX := a.baseChange (Y.presheaf.stalk ((g.toLRSHom.toShHom).hom.base x))
    (X.presheaf.stalk x) _ _
  refine ⟨eM, eD ≪≫ₗ aX, fun l v ↦ ?_⟩
  obtain ⟨U, hxU, s, hs⟩ := exists_germ_eq (dualSheaf M) (a.symm l)
  obtain ⟨V, hVU, hxV, t, ht⟩ := TopCat.Presheaf.exists_le_germ_eq
    (DCAG.SheafOfModules.SheafHomStalk.commVal M).presheaf v hxU
  have hsV := (congrArg a ((germAt_resLE (dualSheaf M) hVU hxV s).trans hs)).trans
    (a.apply_symm_apply l)
  have hd := (LinearEquiv.symm_apply_eq (eD ≪≫ₗ aX)).2 (((congrArg aX
    (heD V hxV (resLE (dualSheaf M) hVU s))).trans (LinearEquiv.baseChange_tmul ..)).trans
      (congrArg _ hsV)).symm
  have hm := (LinearEquiv.symm_apply_eq eM).2 ((heM V hxV t).trans (congrArg _ ht)).symm
  have hlv := (congrArg (fun z ↦ z (germAt (Rc := Y.sheaf) M V _ hxV t)) hsV).trans
    (congrArg (fun w ↦ l w) ht)
  refine (congrArg₂ (fun d w ↦ @dualStalkEquiv X _ hPfp x
    (stalkHom (pullbackDualMap g M) x d) w) hd hm).trans ?_
  exact (pullbackDualMap_dualStalkEquiv_germ g M hPfp x V hxV _ t).trans
    (congrArg (fun z ↦ g.stalkMap x z) hlv)

/-- `g^*(M^∨) ≅ (g^*M)^∨`. -/
@[ega "0 5.4.5" "special case"]
theorem pullbackDualMap_isIso (g : X ⟶ Y) (M : Y.Modules)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M) :
    IsIso (pullbackDualMap g M) := by
  have hMfp : M.IsFinitePresentation := isFinitePresentation_of_isFiniteLocallyFree M hM
  have hPfp : _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
      ((modulePullback g.toLRSHom.toShHom).obj M) :=
    isFinitePresentation_of_isFiniteLocallyFree _ (isFiniteLocallyFree_pullback g M hM)
  refine isIso_of_bijective_stalkHom (pullbackDualMap g M) fun x ↦ ?_
  obtain ⟨hfree, hfinite⟩ := DCAG.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree M
    ((g.toLRSHom.toShHom).hom.base x)
  obtain ⟨eM, e, h⟩ := exists_stalkEquiv_pullbackDualMap g M hPfp x
  let b := @dualStalkEquiv X ((modulePullback g.toLRSHom.toShHom).obj M) hPfp x
  have hk : Function.Bijective (fun d ↦ b (stalkHom (pullbackDualMap g M) x d)) := by
    refine @bijective_of_dual_baseChange _ _ _ _ _ _ _ _ _ _ hfree hfinite _ _ _ _ eM e
      { toFun := fun d ↦ b (stalkHom (pullbackDualMap g M) x d)
        map_add' := fun d d' ↦
          (congrArg b (map_add (stalkHom (pullbackDualMap g M) x) d d')).trans
            (map_add b _ _)
        map_smul' := fun r d ↦
          (congrArg b (LinearMap.map_smul (stalkHom (pullbackDualMap g M) x) r d)).trans
            (LinearEquiv.map_smul b r _) } h
  exact (b.bijective.of_comp_iff' (stalkHom (pullbackDualMap g M) x)).mp hk

end DCAG.Chow

namespace DCAG.Chow

variable {W Y X : Scheme.{u}}

/-- The inverse of an isomorphism of modules undoes it on local sections. -/
theorem iso_inv_val_app_hom_val_app {S : Scheme.{u}} {A B : S.Modules} (e : A ≅ B)
    (V : S.Opens) (x : A.val.obj (op V)) :
    e.inv.val.app (op V) (e.hom.val.app (op V) x) = x :=
  (comp_val_app e.hom e.inv V x).symm.trans
    (congrArg (fun f : A ⟶ A ↦ f.val.app (op V) x) e.hom_inv_id)

section

open DCAG.PullbackUnitGenerators

/-- The tensor product of two morphisms of modules carries the pure tensor of two local sections to
the pure tensor of their images. -/
theorem tensorSheafMap_tensorSheafPure {S : Scheme.{u}} {A A' B B' : S.Modules} (φ : A ⟶ A')
    (ψ : B ⟶ B') (V : S.Opens) (a : A.val.obj (op V)) (b : B.val.obj (op V)) :
    (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((S.toRingedSpace)).presheaf, ((S.toRingedSpace)).IsSheaf⟩)).map
        ((φ, ψ) : (_, _) ⟶ (_, _)))).val.app (op V)
        (tensorSheafPure S A B V (a ⊗ₜ[S.presheaf.obj (op V)] b)) =
      tensorSheafPure S A' B' V
        (φ.val.app (op V) a ⊗ₜ[S.presheaf.obj (op V)] ψ.val.app (op V) b) :=
  tensorSheafMap_app_toTensorSheafSection S.toRingedSpace A B A' B' φ ψ V a b

/-- A morphism of modules applied to equal local sections. -/
theorem val_app_congr {S : Scheme.{u}} {A B : S.Modules} (φ : A ⟶ B) (V : S.Opens)
    {x y : A.val.obj (op V)} (h : x = y) :
    φ.val.app (op V) x = φ.val.app (op V) y :=
  congrArg (φ.val.app (op V)) h

/-- The pure tensor of two local sections depends only on the two sections. -/
theorem tensorSheafPure_congr {S : Scheme.{u}} (A B : S.Modules) (V : S.Opens)
    {a a' : A.val.obj (op V)} {b b' : B.val.obj (op V)} (ha : a = a') (hb : b = b') :
    tensorSheafPure S A B V (a ⊗ₜ[S.presheaf.obj (op V)] b) =
      tensorSheafPure S A B V (a' ⊗ₜ[S.presheaf.obj (op V)] b') := by
  rw [ha, hb]

/-- Two morphisms into a dual module `G^∨` are equal if their values at local sections have the same
values on the sections of `G` over the same open. -/
theorem hom_ext_dualSheaf_of_terminal {S : Scheme.{u}} {F G : S.Modules} {j k : F ⟶ dualSheaf G}
    (h : ∀ (U : S.Opens) (x : F.val.obj (op U)) (y : G.val.obj (op U)),
      dualPairing G (Scheme.Modules.Hom.app j U x) (Over.mk (𝟙 U)) y =
        dualPairing G (Scheme.Modules.Hom.app k U x) (Over.mk (𝟙 U)) y) :
    j = k := by
  refine hom_ext_dualSheaf (fun U x V y => ?_)
  have hj : Scheme.Modules.Hom.app j V.left (F.presheaf.map (homOfLE (leOfHom V.hom)).op x) =
      (dualSheaf G).presheaf.map (homOfLE (leOfHom V.hom)).op
        (Scheme.Modules.Hom.app j U x) :=
    PresheafOfModules.naturality_apply j.val (homOfLE (leOfHom V.hom)).op x
  have hk : Scheme.Modules.Hom.app k V.left (F.presheaf.map (homOfLE (leOfHom V.hom)).op x) =
      (dualSheaf G).presheaf.map (homOfLE (leOfHom V.hom)).op
        (Scheme.Modules.Hom.app k U x) :=
    PresheafOfModules.naturality_apply k.val (homOfLE (leOfHom V.hom)).op x
  refine (DCAG.AlgebraicGeometry.ReflexiveModules.dualPairing_terminal G
      (Scheme.Modules.Hom.app j U x) V y).symm.trans ?_
  refine Eq.trans ?_ (DCAG.AlgebraicGeometry.ReflexiveModules.dualPairing_terminal G
      (Scheme.Modules.Hom.app k U x) V y)
  rw [← hj, ← hk]
  exact h V.left _ y

/-- Two morphisms out of the tensor product of two pullbacks along one morphism are equal if they
agree on the pure tensors of the images of local sections over a common open. -/
theorem tensor_hom_ext_of_pullbackUnit {Z S : Scheme.{u}} (f : Z ⟶ S) (A B : S.Modules)
    {C : Z.Modules}
    {u v : (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩).obj
          (((modulePullback f.toLRSHom.toShHom).obj A))).obj
          (((modulePullback f.toLRSHom.toShHom).obj B))) ⟶ C}
    (h : ∀ (U : S.Opens) (a : A.val.obj (op U)) (b : B.val.obj (op U)),
      u.val.app (op (f ⁻¹ᵁ U)) (tensorSheafPure Z
          ((modulePullback f.toLRSHom.toShHom).obj A)
          ((modulePullback f.toLRSHom.toShHom).obj B) (f ⁻¹ᵁ U)
          (((modulePullbackPushforwardAdjunction f.toLRSHom.toShHom).unit.app A).val.app
              (op U) a ⊗ₜ[Z.presheaf.obj (op (f ⁻¹ᵁ U))]
            ((modulePullbackPushforwardAdjunction f.toLRSHom.toShHom).unit.app B).val.app
              (op U) b)) =
        v.val.app (op (f ⁻¹ᵁ U)) (tensorSheafPure Z
          ((modulePullback f.toLRSHom.toShHom).obj A)
          ((modulePullback f.toLRSHom.toShHom).obj B) (f ⁻¹ᵁ U)
          (((modulePullbackPushforwardAdjunction f.toLRSHom.toShHom).unit.app A).val.app
              (op U) a ⊗ₜ[Z.presheaf.obj (op (f ⁻¹ᵁ U))]
            ((modulePullbackPushforwardAdjunction f.toLRSHom.toShHom).unit.app B).val.app
              (op U) b))) :
    u = v := by
  refine tensor_hom_ext_of_unitSections f.toLRSHom.toShHom f.toLRSHom.toShHom A B
    (fun U x y hx hy => ?_)
  obtain ⟨V₁, g₁, s, rfl⟩ := hx
  obtain ⟨V₂, g₂, m, rfl⟩ := hy
  have hle : U.unop ≤ (Opens.map f.base).obj (V₁.unop ⊓ V₂.unop) := fun z hz =>
    ⟨leOfHom g₁.unop hz, leOfHom g₂.unop hz⟩
  let V₀ : (Opens S.carrier)ᵒᵖ := op (V₁.unop ⊓ V₂.unop)
  let i : (opensMap f.toLRSHom.toShHom).op.obj V₀ ⟶ U := (homOfLE hle).op
  let h₁ : V₁ ⟶ V₀ := (homOfLE (inf_le_left : V₁.unop ⊓ V₂.unop ≤ V₁.unop)).op
  let h₂ : V₂ ⟶ V₀ := (homOfLE (inf_le_right : V₁.unop ⊓ V₂.unop ≤ V₂.unop)).op
  have key : ∀ (M : S.Modules) (V' : (Opens S.carrier)ᵒᵖ) (k : V' ⟶ V₀)
      (g' : (opensMap f.toLRSHom.toShHom).op.obj V' ⟶ U) (x : M.val.obj V'),
      ((modulePullback f.toLRSHom.toShHom).obj M).val.map g'
          (pullbackUnitSection f.toLRSHom.toShHom M V' x) =
        ((modulePullback f.toLRSHom.toShHom).obj M).val.map i
          (pullbackUnitSection f.toLRSHom.toShHom M V₀ (M.val.map k x)) := by
    intro M V' k g' x
    rw [Subsingleton.elim g' ((opensMap f.toLRSHom.toShHom).op.map k ≫ i),
      PresheafOfModules.map_comp_apply]
    exact congrArg _ (pullbackUnitSection_naturality f.toLRSHom.toShHom M k x).symm
  rw [key A V₁ h₁ g₁ s, key B V₂ h₂ g₂ m]
  exact (tensorEvalMap_restrict u i _ _).symm.trans
    ((congrArg (fun z => C.val.map i z)
        (h V₀.unop (A.val.map h₁ s) (B.val.map h₂ m))).trans
      (tensorEvalMap_restrict v i _ _))

end

end DCAG.Chow

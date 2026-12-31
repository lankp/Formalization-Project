/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AlgebraBundleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraInhabitant

/-!
# The tensor, exterior and symmetric algebras of a sheaf of modules

## Main definitions

* `SheafOfModules.TensorExteriorSymmetricAlgebras.ofIso`: the three algebras of `G` from those of `F
  ≅ G`.
* `SheafOfModules.algebras`: the tensor, exterior and symmetric algebras of a module.
* `SheafOfModules.symmetricPowerSheafifyIso`: the symmetric power of a module is the sheafification
  of `U ↦ Sym^n(G(U))`.
* `SheafOfModules.exteriorPowerSheafifyIso`: the exterior power of a module is the sheafification of
  `U ↦ ⋀^n(G(U))`.
* `SheafOfModules.tensorPieceSheafifyIso`: the tensor power of a module is the sheafification of `U
  ↦ T^n(G(U))`.
* `SheafOfModules.ringedSpaceAlgebras`: the tensor, exterior and symmetric algebras of a module on a
  ringed space.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

open scoped TensorProduct

universe v u w

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

/-! ### Transporting a universal degree-one generator along an isomorphism -/

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {M N : SheafOfModules.{w} R}

/-- The composition of an isomorphism with a universal generator of degree one is universal. -/
theorem isUniversal_iso_comp (e : M ≅ N)
    {P : ∀ B : GradedAlgebra.{w, w} R, (M ⟶ B.piece 1) → Prop}
    {Q : ∀ B : GradedAlgebra.{w, w} R, (N ⟶ B.piece 1) → Prop}
    (hPQ : ∀ (B : GradedAlgebra.{w, w} R) (κ : N ⟶ B.piece 1), Q B κ → P B (e.hom ≫ κ))
    (hQP : ∀ (B : GradedAlgebra.{w, w} R) (κ : M ⟶ B.piece 1), P B κ → Q B (e.inv ≫ κ))
    {A : GradedAlgebra.{w, w} R} {ι : M ⟶ A.piece 1} (hA : IsUniversal P A ι) :
    IsUniversal Q A (e.inv ≫ ι) := by
  refine ⟨hQP A ι hA.1, fun B κ hκ ↦ ?_⟩
  obtain ⟨g, hg, hu⟩ := hA.2 B (e.hom ≫ κ) (hPQ B κ hκ)
  refine ⟨g, ?_, fun h hh ↦ hu h ?_⟩
  · change (e.inv ≫ ι) ≫ g.app 1 = κ
    rw [Category.assoc, hg, e.inv_hom_id_assoc]
  · change (e.inv ≫ ι) ≫ h.app 1 = κ at hh
    change ι ≫ h.app 1 = e.hom ≫ κ
    rw [← hh, Category.assoc, e.hom_inv_id_assoc]

end SheafOfModules.GradedAlgebra

/-! ### Transporting the tensor powers along an isomorphism -/

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

section TensorPowers

variable {F G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp)}

/-- The isomorphism of tensor powers of an isomorphism. -/
noncomputable def tensorPowerMapIso (e : F ≅ G) :
    ∀ n : ℕ, tensorPower J F n ≅ tensorPower J G n
  | 0 => Iso.refl _
  | 1 => e
  | n + 2 => (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).mapIso e).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj _).mapIso (tensorPowerMapIso e (n +
          1)))

/-- The isomorphism `tensorPowerMapIso` in degree zero. -/
@[simp]
theorem tensorPowerMapIso_zero (e : F ≅ G) :
    tensorPowerMapIso J e 0 = Iso.refl (tensorPower J F 0) := rfl

/-- The isomorphism `tensorPowerMapIso` in degree one. -/
@[simp]
theorem tensorPowerMapIso_one (e : F ≅ G) : tensorPowerMapIso J e 1 = e := rfl

/-- The isomorphism `tensorPowerMapIso` on a tensor of sections. -/
theorem tensorPowerMapIso_unit_tmul (e : F ≅ G) (n : ℕ) (U : Cᵒᵖ) (s : F.val.obj U)
    (x : (tensorPower J F (n + 1)).val.obj U) :
    (tensorPowerMapIso J e (n + 2)).hom.val.app U
        (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
          (PresheafOfModules.tensorObj F.val (tensorPower J F (n + 1)).val)).app U
          (s ⊗ₜ[Osharp.obj.obj U] x)) =
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
          (PresheafOfModules.tensorObj G.val (tensorPower J G (n + 1)).val)).app U
        (e.hom.val.app U s ⊗ₜ[Osharp.obj.obj U]
          (tensorPowerMapIso J e (n + 1)).hom.val.app U x) :=
  PresheafOfModules.tensorSheafBifunctor_map_unit_tmul J
    (Iso.prod e (tensorPowerMapIso J e (n + 1))).hom U s x

end TensorPowers

/-- Countable coproducts of sheaves of modules, stated directly: instance search for
`HasColimit (Discrete.functor _)` in `SheafOfModules` times out under Lean v4.35.0. -/
local instance : HasColimitsOfShape (Discrete ℕ) (SheafOfModules.{w} (toRingCat J Osharp)) :=
  haveI := PresheafOfModules.hasColimitsOfShape (toRingCat J Osharp).obj (Discrete ℕ)
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
    (toRingCat J Osharp) (Discrete ℕ)

/-! ### Transporting the package along an isomorphism -/

namespace TensorExteriorSymmetricAlgebras

variable {F G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp)}

/-- The isomorphisms `tensorPieceIso` followed by the tensor powers of `e` send the generator to the
generator. -/
theorem tensorGenerator_comp_mapIso (e : F ≅ G) (A : TensorExteriorSymmetricAlgebras J F) :
    (e.inv ≫ A.tensorGenerator) ≫ (A.tensorPieceIso 1 ≪≫ tensorPowerMapIso J e 1).hom = 𝟙 G := by
  have h : A.tensorGenerator ≫ (A.tensorPieceIso 1 ≪≫ tensorPowerMapIso J e 1).hom =
      (tensorPowerMapIso J e 1).hom := by
    rw [Iso.trans_hom, ← Category.assoc, A.tensorPieceIso_one']
    exact Category.id_comp _
  rw [Category.assoc, h]
  exact e.inv_hom_id

/-- The isomorphisms of tensor powers of `e` commute with the multiplication by a section. -/
theorem tensorPowerMapIso_unit_inv_tmul (e : F ≅ G) (n : ℕ) (U : Cᵒᵖ) (s : G.val.obj U)
    (x : (tensorPower J G (n + 1)).val.obj U) :
    (tensorPowerMapIso J e (n + 2)).hom.val.app U
        (PresheafOfModules.Hom.app (PresheafOfModules.tensorSheafUnit F (tensorPower J F (n + 1))) U
          (e.inv.val.app U s ⊗ₜ (tensorPowerMapIso J e (n + 1)).inv.val.app U x)) =
      PresheafOfModules.Hom.app (PresheafOfModules.tensorSheafUnit G (tensorPower J G (n + 1))) U
        (s ⊗ₜ x) := by
  refine (tensorPowerMapIso_unit_tmul J e n U (e.inv.val.app U s)
    ((tensorPowerMapIso J e (n + 1)).inv.val.app U x)).trans ?_
  exact congrArg (fun z ↦ PresheafOfModules.Hom.app
    (PresheafOfModules.tensorSheafUnit G (tensorPower J G (n + 1))) U z)
    (congrArg₂ (· ⊗ₜ[Osharp.obj.obj U] ·) (hom_congr_app_apply e.inv_hom_id U s)
      (hom_congr_app_apply (tensorPowerMapIso J e (n + 1)).inv_hom_id U x))


/-- The three algebras of `G` from those of `F ≅ G`. -/
noncomputable def ofIso (e : F ≅ G) (A : TensorExteriorSymmetricAlgebras J F) :
    TensorExteriorSymmetricAlgebras J G where
  __ := A
  tensorGenerator := e.inv ≫ A.tensorGenerator
  tensor_isTensorAlgebra :=
    GradedAlgebra.isUniversal_iso_comp e (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      A.tensor_isTensorAlgebra
  tensorPieceIso n := A.tensorPieceIso n ≪≫ tensorPowerMapIso J e n
  tensorPieceIso_one := tensorGenerator_comp_mapIso J e A
  tensorPieceIso_mul_left n U s x :=
    (congrArg (fun z ↦ (tensorPowerMapIso J e (n + 2)).hom.val.app U z)
      (A.tensorPieceIso_mul_left n U (e.inv.val.app U s)
        ((tensorPowerMapIso J e (n + 1)).inv.val.app U x))).trans
      (tensorPowerMapIso_unit_inv_tmul J e n U s x)
  tensorDirectSumIso :=
    (Sigma.mapIso fun n : ℕ ↦ (tensorPowerMapIso J e n).symm) ≪≫ A.tensorDirectSumIso
  tensorDirectSumIso_ι n := by
    rw [Iso.trans_hom, ← Category.assoc,
      Sigma.ι_mapIso_hom (fun m : ℕ ↦ (tensorPowerMapIso J e m).symm) n, Category.assoc,
      A.tensorDirectSumIso_ι n, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  exteriorGenerator := e.inv ≫ A.exteriorGenerator
  exterior_isExteriorAlgebra :=
    GradedAlgebra.isUniversal_iso_comp e (fun _ _ hκ ↦ GradedAlgebra.squareZero_comp e.hom hκ)
      (fun _ _ hκ ↦ GradedAlgebra.squareZero_comp e.inv hκ)
      A.exterior_isExteriorAlgebra
  symmetricGenerator := e.inv ≫ A.symmetricGenerator
  symmetric_isSymmetricAlgebra :=
    GradedAlgebra.isUniversal_iso_comp e (fun _ _ hκ ↦ GradedAlgebra.pairwiseCommutes_comp e.hom hκ)
      (fun _ _ hκ ↦ GradedAlgebra.pairwiseCommutes_comp e.inv hκ)
      A.symmetric_isSymmetricAlgebra
  tensorToExterior_extends := by rw [Category.assoc, A.tensorToExterior_extends]
  tensorToSymmetric_extends := by rw [Category.assoc, A.tensorToSymmetric_extends]

end TensorExteriorSymmetricAlgebras

/-! ### Every sheaf of modules has the three algebras -/

section Existence

variable (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp))

/-- A sheaf of modules as a presheaf of modules over the presheaf of commutative rings. -/
noncomputable abbrev valPresheaf :
    PresheafOfModules.{w} (Osharp.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) :=
  (PresheafOfModules.restrictScalars (toRingCatMap J (𝟙 Osharp.obj))).obj G.val

/-- The sheafification of a sheaf of modules is itself. -/
noncomputable def sheafifyValIso :
    (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj (valPresheaf J G) ≅ G :=
  (asIso ((PresheafOfModules.sheafificationAdjunction
    (toRingCatMap J (𝟙 Osharp.obj))).counit)).app G

/-- The three algebras of a module as sheafifications of those of its sections. -/
noncomputable def sheafifiedAlgebras : TensorExteriorSymmetricAlgebras J G :=
  TensorExteriorSymmetricAlgebras.ofIso J (sheafifyValIso J G)
    (tensorExteriorSymmetricAlgebras J (𝟙 Osharp.obj) (valPresheaf J G))

/-- The tensor, exterior and symmetric algebras of a module. -/
noncomputable def algebras : TensorExteriorSymmetricAlgebras J G :=
  sheafifiedAlgebras J G

end Existence

/-! ### The homogeneous pieces are the sheafified sectionwise powers -/

section Pieces

variable {G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp)}
  (A : TensorExteriorSymmetricAlgebras J G) (n : ℕ)

/-- The symmetric power of a module is the sheafification of `U ↦ Sym^n(G(U))`. -/
noncomputable def symmetricPowerSheafifyIso :
    A.symmetricPower n ≅ (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj
      (PresheafOfModules.symPow n (valPresheaf J G)) :=
  TensorExteriorSymmetricAlgebras.symmetricAlgebraIso A (sheafifiedAlgebras J G) (n : ℤ)

/-- The exterior power of a module is the sheafification of `U ↦ ⋀^n(G(U))`. -/
noncomputable def exteriorPowerSheafifyIso :
    A.exteriorPower n ≅ (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj
      (PresheafOfModules.extPow n (valPresheaf J G)) :=
  TensorExteriorSymmetricAlgebras.exteriorAlgebraIso A (sheafifiedAlgebras J G) (n : ℤ)

/-- The tensor power of a module is the sheafification of `U ↦ T^n(G(U))`. -/
noncomputable def tensorPieceSheafifyIso :
    A.tensor.piece (n : ℤ) ≅ (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj
      (PresheafOfModules.tensorPow n (valPresheaf J G)) :=
  TensorExteriorSymmetricAlgebras.tensorAlgebraIso A (sheafifiedAlgebras J G) (n : ℤ)

end Pieces

end SheafOfModules

/-! ### The ringed-space case -/

namespace SheafOfModules

open AlgebraicGeometry TopologicalSpace RingedSpaceModuleAdjunction

variable (X : RingedSpace.{w, w})

/-- The tensor, exterior and symmetric algebras of a module on a ringed space. -/
@[stacks 01CF "the three algebras"]
noncomputable def ringedSpaceAlgebras (F : SheafOfModules.{w} (structureSheafRing X)) :
    TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology X.carrier) F :=
  algebras _ F

end SheafOfModules

end

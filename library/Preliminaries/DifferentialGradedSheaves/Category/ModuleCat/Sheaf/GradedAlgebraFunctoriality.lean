/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Pullback
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.Tags.StacksAttribute

/-!
# The image of a sheaf of graded algebras under a lax monoidal functor

Let `R` and `S` be sheaves of rings on two sites and let `F` be a lax monoidal functor from sheaves
of `R`-modules to sheaves of `S`-modules. A sheaf of graded `R`-algebras `A` has the image `F(A)`, a
sheaf of graded `S`-algebras with the parts `F(A_n)`. This is functorial in `A`. The inverse image
and the direct image along a morphism of ringed topoi are examples.

## Main definitions

* `SheafOfModules.GradedAlgebra.transportedMul`, `SheafOfModules.GradedAlgebra.transportedOne`: the
  multiplication and the unit of `F(A)`
* `SheafOfModules.GradedAlgebra.transport`: the sheaf of graded algebras `F(A)`
* `SheafOfModules.GradedAlgebra.transportHom`, `SheafOfModules.GradedAlgebra.transportFunctor`: the
  functor

## Main results

* `SheafOfModules.GradedAlgebra.mulSheaf_comp_eq_iff`: morphisms of the homogeneous parts preserve
  the products of local sections if and only if they commute with the multiplication morphisms
* `SheafOfModules.GradedAlgebra.transportedMul_assoc`,
  `SheafOfModules.GradedAlgebra.transportedOne_mul`,
  `SheafOfModules.GradedAlgebra.transportedMul_one`: the multiplication of `F(A)` is associative and
  unital
* `SheafOfModules.GradedAlgebra.mulSheaf_transport`,
  `SheafOfModules.GradedAlgebra.oneHom_transport`: the multiplication and the unit morphism of
  `F(A)`

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public section

open CategoryTheory MonoidalCategory CategoryTheory.Sheaf PresheafOfModules
open DCAG (ringPresheaf)

open scoped TensorProduct

universe v₁ v₂ u₁ u₂ w

namespace DCAG.MonoidalGraded

/-! ### A lax monoidal functor transports a multiplicativity square -/

section Naturality

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {E' : Type u₂} [Category.{v₂} E'] [MonoidalCategory E'] (F : E ⥤ E') [F.LaxMonoidal]

/-- A triple of
morphisms `a`, `b`, `c` intertwining two multiplications `m` and `m'` is carried to a triple
intertwining their transports. Together with `DCAG.MonoidalGraded.mapMul_assoc` and the two
unit laws this is everything a graded-algebra transport needs. -/
theorem mapMul_naturality {X Y Z X' Y' Z' : E} (m : X ⊗ Y ⟶ Z) (m' : X' ⊗ Y' ⟶ Z')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (h : m ≫ c = (a ⊗ₘ b) ≫ m') :
    mapMul F m ≫ F.map c = (F.map a ⊗ₘ F.map b) ≫ mapMul F m' := by
  have h' : F.map m ≫ F.map c = F.map (a ⊗ₘ b) ≫ F.map m' := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  simp only [mapMul, Category.assoc, h', Functor.LaxMonoidal.μ_natural_assoc]

end Naturality

end DCAG.MonoidalGraded

namespace DCAG.TensorSheafWorld

/-! ### The tensor product of two morphisms on local pure tensors -/

section TensorHom

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (Osharp : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategory

variable (hO : Presheaf.IsSheaf J
    (ringPresheaf Osharp.obj)) (V : Cᵒᵖ)

include hO

/-- The tensor product of two morphisms of sheaves of modules on a local pure tensor, in
the tensor-bifunctor spelling. This is the two whiskering formulas of Tag 01CA composed along
`CategoryTheory.MonoidalCategory.tensorHom_def`. -/
theorem tensorHom_val_app_tensorSheafUnit
    {M M' N N' : SheafOfModules.{w} (toRingCat J Osharp)} (f : M ⟶ M') (g : N ⟶ N')
    (m : M.val.obj V) (n : N.val.obj V) :
    (f ⊗ₘ g).val.app V ((tensorSheafUnit M N).app V (m ⊗ₜ n)) =
      (tensorSheafUnit M' N').app V (f.val.app V m ⊗ₜ g.val.app V n) :=
  (congrArg (fun φ : M ⊗ N ⟶ M' ⊗ N' ↦
        φ.val.app V ((tensorSheafUnit M N).app V (m ⊗ₜ n))) (tensorHom_def f g)).trans
    ((congrArg ((M' ◁ g).val.app V)
        (whiskerRight_val_app_tensorSheafUnit Osharp hO V f N m n)).trans
      (whiskerLeft_val_app_tensorSheafUnit Osharp hO V M' g (f.val.app V m) n))

end TensorHom

end DCAG.TensorSheafWorld

namespace SheafOfModules.GradedAlgebra

/-! ### `ofMorphismData` is a section of the morphism-level reading -/

section OfMorphismData

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.TensorSheafWorld.monoidalCategory

variable (hO : Presheaf.IsSheaf J
    (ringPresheaf Osharp.obj))
  (piece : ℤ → SheafOfModules.{w} (toRingCat J Osharp))
  (mul : ∀ i j : ℤ, piece i ⊗ piece j ⟶ piece (i + j))
  (one : 𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)) ⟶ piece 0)
  (hassoc : ∀ i j k : ℤ, mul i j ▷ piece k ≫ mul (i + j) k =
    (α_ (piece i) (piece j) (piece k)).hom ≫ piece i ◁ mul j k ≫ mul i (j + k) ≫
      eqToHom (congrArg piece (add_assoc i j k).symm))
  (hone : ∀ i : ℤ, one ▷ piece i ≫ mul 0 i =
    (λ_ (piece i)).hom ≫ eqToHom (congrArg piece (zero_add i).symm))
  (hone' : ∀ i : ℤ, piece i ◁ one ≫ mul i 0 =
    (ρ_ (piece i)).hom ≫ eqToHom (congrArg piece (add_zero i).symm))

include hO

/-- The morphism-level multiplication of `ofMorphismData` is the given one. The structure
field is the bilinear map on local sections that a morphism out of the tensor product sheaf
induces, and `mulSheaf` descends a bilinear map back to such a morphism; the two are inverse to
each other. -/
theorem mulSheaf_ofMorphismData (i j : ℤ) :
    mulSheaf (ofMorphismData hO piece mul one hassoc hone hone') i j = mul i j := by
  refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := Osharp) (F := piece i)
    (G := piece j) (Q := piece (i + j)) fun U x y ↦ ?_
  exact mulSheaf_unit (ofMorphismData hO piece mul one hassoc hone hone') i j U x y

/-- The morphism-level unit of `ofMorphismData` is the given one. -/
theorem oneHom_ofMorphismData :
    oneHom (ofMorphismData hO piece mul one hassoc hone hone') = one :=
  (piece 0).unitHomEquiv.symm_apply_apply one

end OfMorphismData

/-! ### The morphism-level reading of a homomorphism of sheaves of graded algebras -/

section Hom

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.TensorSheafWorld.monoidalCategory

variable (hO : Presheaf.IsSheaf J
    (ringPresheaf Osharp.obj))
  (A B : GradedAlgebra.{w, w} (toRingCat J Osharp))
  (φ : ∀ n : ℤ, A.piece n ⟶ B.piece n) (i j : ℤ)

include hO

/-- The
right-hand side is the `map_mul` field of `SheafOfModules.GradedAlgebra.Hom`; the left-hand
side is the form a monoidal functor transports. -/
theorem mulSheaf_comp_eq_iff :
    mulSheaf A i j ≫ φ (i + j) = (φ i ⊗ₘ φ j) ≫ mulSheaf B i j ↔
      ∀ (U : Cᵒᵖ) (x : (A.piece i).val.obj U) (y : (A.piece j).val.obj U),
        (φ (i + j)).val.app U ((A.mul i j).app U x y) =
          (B.mul i j).app U ((φ i).val.app U x) ((φ j).val.app U y) := by
  refine ⟨fun h U x y ↦ ?_, fun h ↦ ?_⟩
  · exact (congrArg ((φ (i + j)).val.app U) (mulSheaf_unit A i j U x y).symm).trans
      ((congrArg (fun ψ : ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj (A.piece i)).obj
          (A.piece j) ⟶ B.piece (i + j) ↦
            ψ.val.app U ((tensorSheafUnit (A.piece i) (A.piece j)).app U (x ⊗ₜ y))) h).trans
        ((congrArg ((mulSheaf B i j).val.app U)
            (DCAG.TensorSheafWorld.tensorHom_val_app_tensorSheafUnit Osharp hO U
              (φ i) (φ j) x y)).trans
          (mulSheaf_unit B i j U ((φ i).val.app U x) ((φ j).val.app U y))))
  · refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := Osharp) (F := A.piece i)
      (G := A.piece j) (Q := B.piece (i + j)) fun U x y ↦ ?_
    exact (congrArg ((φ (i + j)).val.app U) (mulSheaf_unit A i j U x y)).trans
      ((h U x y).trans
        ((mulSheaf_unit B i j U ((φ i).val.app U x) ((φ j).val.app U y)).symm.trans
          (congrArg ((mulSheaf B i j).val.app U)
            (DCAG.TensorSheafWorld.tensorHom_val_app_tensorSheafUnit Osharp hO U
              (φ i) (φ j) x y).symm)))

end Hom

/-! ### Transport along a lax monoidal functor -/

section Transport

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Psharp : Sheaf K CommRingCat.{w}}
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]

attribute [local instance] DCAG.TensorSheafWorld.monoidalCategory

variable (F : SheafOfModules.{w} (toRingCat J Osharp) ⥤ SheafOfModules.{w} (toRingCat K Psharp))
  [F.LaxMonoidal] (A : GradedAlgebra.{w, w} (toRingCat J Osharp))

/-- The transported multiplication `F(A_i) ⊗ F(A_j) ⟶ F(A_{i+j})`: the multiplication of
`A` in degrees `i` and `j`, conjugated by the tensorator of `F`. -/
noncomputable def transportedMul (i j : ℤ) :
    F.obj (A.piece i) ⊗ F.obj (A.piece j) ⟶ F.obj (A.piece (i + j)) :=
  DCAG.MonoidalGraded.mapMul F (X := A.piece i) (Y := A.piece j) (Z := A.piece (i + j))
    (mulSheaf A i j)

/-- The transported unit `𝟙_ ⟶ F(A_0)`: the global unit of `A`, conjugated by the unit
morphism of `F`. -/
noncomputable def transportedOne :
    𝟙_ (SheafOfModules.{w} (toRingCat K Psharp)) ⟶ F.obj (A.piece 0) :=
  DCAG.MonoidalGraded.mapOne F (X := A.piece 0) (oneHom A)

variable (hO : Presheaf.IsSheaf J
  (ringPresheaf Osharp.obj))

include hO

/-- The transported multiplication is associative, as an equality of morphisms out of
`F(A_i) ⊗ F(A_j) ⊗ F(A_k)`. -/
theorem transportedMul_assoc (i j k : ℤ) :
    transportedMul F A i j ▷ F.obj (A.piece k) ≫ transportedMul F A (i + j) k =
      (α_ (F.obj (A.piece i)) (F.obj (A.piece j)) (F.obj (A.piece k))).hom ≫
        F.obj (A.piece i) ◁ transportedMul F A j k ≫ transportedMul F A i (j + k) ≫
          eqToHom (congrArg (fun n ↦ F.obj (A.piece n)) (add_assoc i j k).symm) := by
  refine (DCAG.MonoidalGraded.mapMul_assoc F (mulSheaf A i j) (mulSheaf A j k)
    (mulSheaf A (i + j) k)
    (mulSheaf A i (j + k) ≫ eqToHom (congrArg A.piece (add_assoc i j k).symm))
    (DCAG.TensorSheafWorld.mulSheaf_assoc Osharp hO A i j k)).trans ?_
  rw [DCAG.MonoidalGraded.mapMul_comp F (mulSheaf A i (j + k)), eqToHom_map]
  dsimp only [transportedMul]

/-- The transported unit is a left identity, as an equality of morphisms. -/
theorem transportedOne_mul (i : ℤ) :
    transportedOne F A ▷ F.obj (A.piece i) ≫ transportedMul F A 0 i =
      (λ_ (F.obj (A.piece i))).hom ≫
        eqToHom (congrArg (fun n ↦ F.obj (A.piece n)) (zero_add i).symm) := by
  refine (DCAG.MonoidalGraded.mapOne_mul F (oneHom A) (mulSheaf A 0 i)
    (eqToHom (congrArg A.piece (zero_add i).symm)) (mulSheaf_one_mul A hO i)).trans ?_
  rw [eqToHom_map]

/-- The transported unit is a right identity, as an equality of morphisms. -/
theorem transportedMul_one (i : ℤ) :
    F.obj (A.piece i) ◁ transportedOne F A ≫ transportedMul F A i 0 =
      (ρ_ (F.obj (A.piece i))).hom ≫
        eqToHom (congrArg (fun n ↦ F.obj (A.piece n)) (add_zero i).symm) := by
  refine (DCAG.MonoidalGraded.mapMul_one F (oneHom A) (mulSheaf A i 0)
    (eqToHom (congrArg A.piece (add_zero i).symm)) (mulSheaf_mul_one A hO i)).trans ?_
  rw [eqToHom_map]

variable (hP : Presheaf.IsSheaf K
  (ringPresheaf Psharp.obj))

include hP

/-- The transport of a sheaf of graded algebras along a lax monoidal functor between
categories of sheaves of modules, with homogeneous pieces the images `F(A_n)` of those of
`A`. -/
@[stacks 0FQX "graded_algebra_pushforward, graded_algebra_pullback"]
noncomputable def transport : GradedAlgebra.{w, w} (toRingCat K Psharp) :=
  ofMorphismData (Osharp := Psharp) hP (fun n ↦ F.obj (A.piece n)) (transportedMul F A)
    (transportedOne F A) (transportedMul_assoc F A hO) (transportedOne_mul F A hO)
    (transportedMul_one F A hO)

/-- The homogeneous pieces of `F(A)` are the images of those of `A`. -/
theorem transport_piece (n : ℤ) : (transport F A hO hP).piece n = F.obj (A.piece n) := rfl

/-- The morphism-level multiplication of `F(A)` is the transported multiplication. -/
@[simp]
theorem mulSheaf_transport (i j : ℤ) :
    mulSheaf (transport F A hO hP) i j = transportedMul F A i j :=
  mulSheaf_ofMorphismData hP _ _ _ _ _ _ i j

/-- The morphism-level unit of `F(A)` is the transported unit. -/
@[simp]
theorem oneHom_transport : oneHom (transport F A hO hP) = transportedOne F A :=
  oneHom_ofMorphismData hP _ _ _ _ _ _

end Transport

/-! ### Functoriality of the transport -/

section Functoriality

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Psharp : Sheaf K CommRingCat.{w}}
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]

attribute [local instance] DCAG.TensorSheafWorld.monoidalCategory

variable (F : SheafOfModules.{w} (toRingCat J Osharp) ⥤ SheafOfModules.{w} (toRingCat K Psharp))
  [F.LaxMonoidal]
  (hO : Presheaf.IsSheaf J
    (ringPresheaf Osharp.obj))
  (hP : Presheaf.IsSheaf K
    (ringPresheaf Psharp.obj))

include hO

/-- The degreewise image of a homomorphism of sheaves of graded algebras intertwines the
transported multiplications. -/
theorem transportedMul_comp {A B : GradedAlgebra.{w, w} (toRingCat J Osharp)} (φ : A ⟶ B)
    (i j : ℤ) :
    transportedMul F A i j ≫ F.map (φ.app (i + j)) =
      (F.map (φ.app i) ⊗ₘ F.map (φ.app j)) ≫ transportedMul F B i j :=
  DCAG.MonoidalGraded.mapMul_naturality F (mulSheaf A i j) (mulSheaf B i j)
    (φ.app i) (φ.app j) (φ.app (i + j))
    ((mulSheaf_comp_eq_iff hO A B φ.app i j).mpr (φ.map_mul i j))

include hP

/-- Degreewise it is `F` applied to the component. -/
noncomputable def transportHom {A B : GradedAlgebra.{w, w} (toRingCat J Osharp)} (φ : A ⟶ B) :
    transport F A hO hP ⟶ transport F B hO hP where
  app n := F.map (φ.app n)
  map_mul i j := by
    refine (mulSheaf_comp_eq_iff hP (transport F A hO hP) (transport F B hO hP)
      (fun n ↦ F.map (φ.app n)) i j).mp ?_
    simp only [mulSheaf_transport]
    exact transportedMul_comp F hO φ i j

/-- The degree-`n` component of `transportHom F hO hP φ` is `F.map (φ.app n)`. -/
@[simp]
theorem transportHom_app {A B : GradedAlgebra.{w, w} (toRingCat J Osharp)} (φ : A ⟶ B) (n : ℤ) :
    (transportHom F hO hP φ).app n = F.map (φ.app n) :=
  rfl

/-- A lax monoidal functor between categories of sheaves of modules induces a functor between
the categories of sheaves of graded algebras. -/
@[stacks 0FQX "graded_algebra_pushforward, graded_algebra_pullback: functoriality"]
noncomputable def transportFunctor :
    GradedAlgebra.{w, w} (toRingCat J Osharp) ⥤ GradedAlgebra.{w, w} (toRingCat K Psharp) where
  obj A := transport F A hO hP
  map φ := transportHom F hO hP φ
  map_id _ := Hom.ext fun n ↦ by simp [transport_piece]
  map_comp _ _ := Hom.ext fun n ↦ by simp [transport_piece]

/-- The functor `transportFunctor F hO hP` sends a sheaf of graded algebras `A` to
`transport F A hO hP`. -/
@[simp]
theorem transportFunctor_obj (A : GradedAlgebra.{w, w} (toRingCat J Osharp)) :
    (transportFunctor F hO hP).obj A = transport F A hO hP :=
  rfl

/-- The degree-`n` component of the image of `φ` under `transportFunctor F hO hP` is
`F.map (φ.app n)`. -/
@[simp]
theorem transportFunctor_map_app {A B : GradedAlgebra.{w, w} (toRingCat J Osharp)} (φ : A ⟶ B)
    (n : ℤ) : ((transportFunctor F hO hP).map φ).app n = F.map (φ.app n) :=
  rfl

end Functoriality

end SheafOfModules.GradedAlgebra

end

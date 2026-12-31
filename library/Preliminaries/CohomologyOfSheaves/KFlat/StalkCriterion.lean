/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/StalkCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.CohomologyOnSites.KFlat.KFlatComplexesDefinition
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.OfSheaf
public import Preliminaries.SheavesOfModules.Skyscraper
public import Preliminaries.SheavesOfModules.StalkKFlat
public import Preliminaries.SheavesOfModules.StalkTotalComplex
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
import Preliminaries.Tags.StacksAttribute

/-!
# The stalk criterion for K-flatness

A complex `K` of modules on a ringed space `(X, O_X)` is K-flat if and only if for every `x : X` the
complex `K_x` of `O_{X,x}`-modules is K-flat ([Stacks, Tag 06YB]).

Acyclicity of `Tot(F ⊗_{O_X} K)` is tested at the stalks, where that complex becomes `Tot(F_x
⊗_{O_{X,x}} K_x)`. In the other direction an acyclic complex of `O_{X,x}`-modules is the stalk of
its skyscraper complex, which is acyclic.

## Main definitions

* `DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorIso`: the stalk of a tensor product is the
  tensor product of the stalks ([Stacks, Tag 01CB]), over the `RingCat`-valued stalk ring.
* `DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorComplexIso`: the stalk of the total tensor
  complex is the total tensor complex of the stalks.
* `DCAG.SheafOfModules.KFlatStalkCriterion.stalkComplexSkyscraperIso`: the stalk complex of a
  skyscraper complex.

## Main results

* `DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise`: the stalk criterion.
* `DCAG.SheafOfModules.KFlatStalkCriterion.stalkSMul_eq`: the actions of the two stalk rings on the
  stalk of a module agree.

## Implementation notes

The stalk ring occurs as a stalk in `CommRingCat`, where [Stacks, Tag 01CB] is proved, and as a
stalk in `RingCat`, over which `AlgebraicGeometry.SheafOfModules.stalkFunctor` takes its modules.
The two are isomorphic by `SemilinearStalk.commStalkRingEquiv`, and not equal.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory Opposite
open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.SheafOfModules.KFlatStalkCriterion

section Space

variable (Y : AlgebraicGeometry.RingedSpace.{u, u}) (x : Y.carrier)

/-- The monoidal structure on presheaves of `O_Y`-modules, for the presheaf of rings
`(structureSheafRing Y).obj`. Instance search does not unfold `structureSheafRing`. -/
instance monoidalCategoryStructPresheafOfModules :
    MonoidalCategoryStruct (PresheafOfModules.{u} (structureSheafRing Y).obj) :=
  inferInstanceAs (MonoidalCategoryStruct
    (PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat)))

/-- The `CommRingCat`-valued and the `RingCat`-valued stalk ring act on the stalk of a module in the
same way. -/
theorem stalkSMul_eq (M : PresheafOfModules.{u} (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y))
    (s : TopCat.Presheaf.stalk (C := RingCat.{u}) (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y)
      x)
    (m : DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M x) :
    (SemilinearStalk.commStalkRingEquiv Y.presheaf x s) • m = s • m := by
  obtain ⟨U₁, hU₁, r₀, hr⟩ := TopCat.Presheaf.exists_germ_eq
    (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) s
  obtain ⟨U₂, hU₂, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq
    (C := AddCommGrpCat.{u}) M.presheaf m
  have hmem : x ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  have hr' : TopCat.Presheaf.germ (C := RingCat.{u}) (DCAG.SheafOfModules.TensorStalkRingedSpace.O
    Y) (U₁ ⊓ U₂) x hmem
      ((DCAG.SheafOfModules.TensorStalkRingedSpace.O Y).map (homOfLE inf_le_left).op r₀) = s := by
    rw [TopCat.Presheaf.germ_res_apply (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y)
      (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) x hmem r₀]
    exact hr
  have hm' : TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.presheaf (U₁ ⊓ U₂) x hmem
      (M.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op m₀) = m := by
    rw [TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) M.presheaf
      (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) x hmem m₀]
    exact hm
  rw [← hr', ← hm', SemilinearStalk.commStalkRingEquiv_germ]
  exact (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul Y M x (U₁ ⊓ U₂) hmem
      ((DCAG.SheafOfModules.TensorStalkRingedSpace.O Y).map (homOfLE inf_le_left).op r₀)
      (M.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op m₀)).symm.trans
    (PresheafOfModules.germ_ringCat_smul M x (U₁ ⊓ U₂) hmem
      ((DCAG.SheafOfModules.TensorStalkRingedSpace.O Y).map (homOfLE inf_le_left).op r₀)
      (M.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op m₀))

/-- The `RingCat`-valued stalk ring to the `CommRingCat`-valued one. -/
def toCommStalkRing : ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
  (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x) →+*
    ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y x) :=
  (SemilinearStalk.commStalkRingEquiv Y.presheaf x).toRingHom

/-- The `CommRingCat`-valued stalk ring to the `RingCat`-valued one. -/
def ofCommStalkRing : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y x) →+*
    ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (DCAG.SheafOfModules.TensorStalkRingedSpace.O
      Y) x) :=
  (SemilinearStalk.commStalkRingEquiv Y.presheaf x).symm.toRingHom

/-- `toCommStalkRing` and `ofCommStalkRing` are mutually inverse ring homomorphisms. -/
instance ringHomInvPair_toCommStalkRing :
    RingHomInvPair (toCommStalkRing Y x) (ofCommStalkRing Y x) :=
  RingHomInvPair.of_ringEquiv (SemilinearStalk.commStalkRingEquiv Y.presheaf x)

/-- `ofCommStalkRing` and `toCommStalkRing` are mutually inverse ring homomorphisms. -/
instance ringHomInvPair_ofCommStalkRing :
    RingHomInvPair (ofCommStalkRing Y x) (toCommStalkRing Y x) :=
  RingHomInvPair.of_ringEquiv_symm (SemilinearStalk.commStalkRingEquiv Y.presheaf x)

/-- The identity on the stalk of a module, as a semilinear equivalence from the module over the
`CommRingCat`-valued stalk ring to the one over the `RingCat`-valued stalk ring. -/
def stalkSemilinearId (M : PresheafOfModules.{u} (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y))
  :
    ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M x) ≃ₛₗ[ofCommStalkRing Y x]
      ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M x) where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' t m := by
    have h := stalkSMul_eq Y x M ((SemilinearStalk.commStalkRingEquiv Y.presheaf x).symm t) m
    rwa [RingEquiv.apply_symm_apply] at h
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tensor product of two module stalks over the `CommRingCat`-valued stalk ring is the
tensor product over the `RingCat`-valued one, semilinearly. -/
def stalkTensorRingEquiv (M N : PresheafOfModules.{u}
  (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y)) :
    (ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M x) ⊗[ToType
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y x)]
        ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y N x)) ≃ₛₗ[ofCommStalkRing Y
          x]
      (ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M x)
        ⊗[ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x)]
          ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y N x)) :=
  TensorProduct.congr (stalkSemilinearId Y x M) (stalkSemilinearId Y x N)

/-- The stalk of a tensor product is the tensor product of the stalks ([Stacks, Tag 01CB]), over the
`RingCat`-valued stalk ring. -/
def stalkTensorLinearEquiv (F G : SheafOfModules.{u}
  (structureSheafRing Y)) :
    letI := PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier
      (R := DCAG.SheafOfModules.TensorStalkRingedSpace.O Y)
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Y.presheaf, Y.IsSheaf⟩).obj F).obj G).val x
    ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Y.presheaf, Y.IsSheaf⟩).obj F).obj G).val x)
      ≃ₗ[ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x)]
      (ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y F.val x)
        ⊗[ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x)]
          ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y G.val x)) := by
  letI := PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier
    (R := DCAG.SheafOfModules.TensorStalkRingedSpace.O Y)
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj F).obj G).val x
  exact ((stalkSemilinearId Y x (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj F).obj G).val).symm.trans
    (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso Y x F G)).trans
    (stalkTensorRingEquiv Y x F.val G.val)

/-- The stalk of a tensor product is the tensor product of the stalks, as an isomorphism in
`ModuleCat`. -/
def stalkTensorIso (F G : SheafOfModules.{u}
  (structureSheafRing Y)) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafRing Y) x).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y.presheaf, Y.IsSheaf⟩).obj F).obj G) ≅
      ((MonoidalCategory.curriedTensor (ModuleCat.{u}
            (TopCat.Presheaf.stalk (C := RingCat.{u})
              (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x))).obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafRing Y) x).obj F)).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafRing Y) x).obj G) :=
  LinearEquiv.toModuleIso (stalkTensorLinearEquiv Y x F G)

/-- The semilinear transport commutes with a tensor product of maps. -/
theorem stalkTensorRingEquiv_map (M M' N N' : PresheafOfModules.{u}
  (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y))
    (a : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M x) →ₗ[ToType
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y x)]
      ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M' x))
    (b : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y N x) →ₗ[ToType
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y x)]
      ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y N' x))
    (a' : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M x)
        →ₗ[ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x)]
      ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M' x))
    (b' : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y N x)
        →ₗ[ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x)]
      ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y N' x))
    (ha : ∀ m, a m = a' m) (hb : ∀ n, b n = b' n)
    (w : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y M x) ⊗[ToType
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y x)]
      ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y N x)) :
    stalkTensorRingEquiv Y x M' N' (TensorProduct.map a b w) =
      TensorProduct.map a' b' (stalkTensorRingEquiv Y x M N w) := by
  induction w using TensorProduct.inductionOn with
  | tmul m n =>
      rw [TensorProduct.map_tmul]
      change a m ⊗ₜ b n = TensorProduct.map a' b' (m ⊗ₜ n)
      rw [TensorProduct.map_tmul, ha, hb]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

section Bridge

variable {F F' G G' : SheafOfModules.{u}
  (structureSheafRing Y)}

/-- The identity induces the identity on stalks. -/
theorem stalkMapL_id (G : SheafOfModules.{u}
  (structureSheafRing Y))
    (n : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y G.val x)) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL Y G.val G.val
      (CategoryTheory.CategoryStruct.id G).val x n = n := by
  have h : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y)).map
        (𝟙 G.val)) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun k ↦ k.hom n) h

/-- `stalkTensorIso` is natural in a pair of maps, given the maps on stalks. -/
private theorem stalkTensorIso_naturality_aux {G G' : SheafOfModules.{u} (structureSheafRing Y)}
    (f : F ⟶ F') (g : G ⟶ G')
    (a : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y F.val x) →ₗ[ToType
      (TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x)]
      ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y F'.val x))
    (b : ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y G.val x)
      →ₗ[ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x)]
      ToType (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y G'.val x))
    (ha : ∀ m, DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL Y F.val F'.val f.val x m =
      a m)
    (hb : ∀ n, DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL Y G.val G'.val g.val x n =
      b n) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing Y) x).map
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y.presheaf, Y.IsSheaf⟩).map f).app G ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y.presheaf, Y.IsSheaf⟩).obj F').map g) ≫ (stalkTensorIso Y x F' G').hom =
      (stalkTensorIso Y x F G).hom ≫ ModuleCat.ofHom (TensorProduct.map a b) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  let := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule Y
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj F).obj
      G).val x
  have hz := LinearMap.congr_fun
    (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso_natural Y x F G F' G' f g) z
  exact (congrArg (fun t ↦ stalkTensorRingEquiv Y x F'.val G'.val t) hz.symm).trans
    (stalkTensorRingEquiv_map Y x F.val F'.val G.val G'.val _ _ a b (fun m ↦ ha m) hb _)

/-- `stalkTensorIso` is natural in the left variable. -/
theorem stalkTensorIso_naturality_left (f : F ⟶ F')
    (G : SheafOfModules.{u} (structureSheafRing Y)) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafRing Y) x).map
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨Y.presheaf, Y.IsSheaf⟩).map f).app G) ≫
        (stalkTensorIso Y x F' G).hom =
      (stalkTensorIso Y x F G).hom ≫
        ((MonoidalCategory.curriedTensor (ModuleCat.{u}
            (TopCat.Presheaf.stalk (C := RingCat.{u})
              (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x))).map
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafRing Y) x).map f)).app
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafRing Y) x).obj G) := by
  rw [← Category.comp_id (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).map f).app G),
    ← CategoryTheory.Functor.map_id ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj F') G]
  exact stalkTensorIso_naturality_aux Y x f (𝟙 G) _ LinearMap.id (fun _ ↦ rfl)
    (stalkMapL_id Y x G)

/-- `stalkTensorIso` is natural in the right variable. -/
theorem stalkTensorIso_naturality_right
    (F : SheafOfModules.{u} (structureSheafRing Y)) (g
      : G ⟶ G') :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafRing Y) x).map
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨Y.presheaf, Y.IsSheaf⟩).obj F).map g) ≫
        (stalkTensorIso Y x F G').hom =
      (stalkTensorIso Y x F G).hom ≫
        ((MonoidalCategory.curriedTensor (ModuleCat.{u}
            (TopCat.Presheaf.stalk (C := RingCat.{u})
              (DCAG.SheafOfModules.TensorStalkRingedSpace.O Y) x))).obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafRing Y) x).obj F)).map
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafRing Y) x).map g) := by
  rw [← Category.id_comp (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj F).map g),
    ← NatTrans.id_app ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj F) G,
    ← CategoryTheory.Functor.map_id (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩) F]
  exact stalkTensorIso_naturality_aux Y x (𝟙 F) g LinearMap.id _ (stalkMapL_id Y x F)
    (fun _ ↦ rfl)

end Bridge

end Space

section Site

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)

open AlgebraicGeometry.SheafOfModules

/-- The monoidal structure on modules over the `RingCat`-valued stalk ring. Mathlib's instance is
stated for the ring structure derived from a `CommRing`, which is the same by definition. -/
instance monoidalStalkModuleCat :
    MonoidalCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) :=
  ModuleCat.monoidalCategory

/-- The tensor product over the `RingCat`-valued stalk ring is additive in each variable. -/
instance monoidalPreadditiveStalkModuleCat :
    MonoidalPreadditive (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) :=
  inferInstanceAs (MonoidalPreadditive (@ModuleCat.{u} _
    (@CommRing.toRing _ (DCAG.StalkTensor.commRingStalkRingSheaf R x))))

/-- The stalk of the total tensor complex is the total tensor complex of the stalks. -/
def stalkTensorComplexIso
    (K L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R))
      ℤ) :
    letI := fun (left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ↦
      DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} R left
    letI : HomologicalComplex.HasMapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R) (ComplexShape.up ℤ) :=
      DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor R K L
    stalkComplex R x
        (HomologicalComplex.mapBifunctor K L
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R) (ComplexShape.up ℤ)) ≅
      HomologicalComplex.mapBifunctor (stalkComplex R x K) (stalkComplex R x L)
        (MonoidalCategory.curriedTensor (ModuleCat.{u}
          (TopCat.Presheaf.stalk (C := RingCat.{u})
            (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)))
        (ComplexShape.up ℤ) := by
  letI := fun (left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ↦
    DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} R left
  letI : HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R) (ComplexShape.up ℤ) :=
    DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor R K L
  exact stalkTotalComplexIso (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R)
    (MonoidalCategory.curriedTensor (ModuleCat.{u}
      (TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)))
    (stalkTensorIso (ringedSpaceOfSheaf R) x)
    (fun f N ↦ stalkTensorIso_naturality_left (ringedSpaceOfSheaf R) x f N)
    (fun M {_ _} g ↦ stalkTensorIso_naturality_right (ringedSpaceOfSheaf R) x M g) K L

/-- The stalk at `x` of the skyscraper complex at `x` is the complex one started with. -/
def stalkComplexSkyscraperIso
    (Mc : CochainComplex (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) ℤ) :
    letI := skyscraperFunctor_additive (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf R) x
    stalkComplex R x ((Functor.mapHomologicalComplex
      (skyscraperFunctor (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x)
      (ComplexShape.up ℤ)).obj Mc) ≅ Mc := by
  letI := skyscraperFunctor_additive (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf R) x
  letI := stalkFunctor_additive (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf R) x
  change ((stalkFunctor (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf R) x).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj
      (((skyscraperFunctor (X := X)
          (DCAG.SheafOfModules.Tensor.ringSheaf R) x).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Mc) ≅ Mc
  exact (Functor.mapHomologicalComplexCompIso
    (skyscraperStalkIso (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x)
    (ComplexShape.up ℤ)).app Mc ≪≫
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app Mc

/-- The skyscraper complex of an acyclic complex of modules over the stalk ring is acyclic. -/
private lemma acyclic_skyscraperComplex
    {M : CochainComplex (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) ℤ} (hM : M.Acyclic) :
    letI := skyscraperFunctor_additive (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf R) x
    (((skyscraperFunctor (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)
      x).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).Acyclic :=
  have := skyscraperFunctor_additive (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf R) x
  have := skyscraperFunctor_preservesFiniteLimits (X := X)
    (DCAG.SheafOfModules.Tensor.ringSheaf R) x
  have := skyscraperFunctor_preservesFiniteColimits (X := X)
    (DCAG.SheafOfModules.Tensor.ringSheaf R) x
  HomologicalComplex.Acyclic.map _ hM

/-- A complex of sheaves of modules on a ringed space is K-flat if and only if
its complex of stalks at every point is K-flat over the stalk of the structure sheaf. -/
@[stacks 06YB]
theorem kFlat_iff_stalkwise
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) ℤ)
      :
    letI := fun (left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ↦
      DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} R left
    letI : ∀ (left right : CochainComplex
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ),
        HomologicalComplex.HasMapBifunctor left right
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R) (ComplexShape.up ℤ) :=
      fun left right ↦ DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor R left right
    DCAG.SheafOfModules.KFlat.{u, u, u} R K ↔ KFlatStalkwise R K := by
  let := fun (left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ↦
    DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} R left
  let : ∀ (left right : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ),
      HomologicalComplex.HasMapBifunctor left right
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R) (ComplexShape.up ℤ) :=
    fun left right ↦ DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor R left right
  constructor
  · intro h x' Mc hMc
    have := skyscraperFunctor_additive (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf R) x'
    have h2 := (acyclic_iff_forall_stalk_acyclic
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) _).1
      (h _ (acyclic_skyscraperComplex R x' hMc)) x'
    have h3 := HomologicalComplex.Acyclic.of_iso
      (stalkTensorComplexIso R x' ((Functor.mapHomologicalComplex
        (skyscraperFunctor (X := X) (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x')
        (ComplexShape.up ℤ)).obj Mc) K) h2
    exact HomologicalComplex.Acyclic.of_iso
      ((((MonoidalCategory.curriedTensor (ModuleCat.{u} (TopCat.Presheaf.stalk
          (C := RingCat.{u}) (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj
            x'))).map₂HomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).mapIso
          (stalkComplexSkyscraperIso R x' Mc)).app (stalkComplex R x' K)) h3
  · intro h F hF
    rw [acyclic_iff_forall_stalk_acyclic (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)]
    intro x'
    exact HomologicalComplex.Acyclic.of_iso (stalkTensorComplexIso R x' F K).symm
      (h x' (stalkComplex R x' F)
        ((acyclic_iff_forall_stalk_acyclic (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) F).1
          hF x'))

end Site

end DCAG.SheafOfModules.KFlatStalkCriterion

end

end

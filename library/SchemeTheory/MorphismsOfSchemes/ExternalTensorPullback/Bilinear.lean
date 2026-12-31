/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/ExternalTensorFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import SchemeTheory.CohomologyOfSchemes.DerivedVarieties.ExternalTensor.Basic
public import SchemeTheory.DeRhamCohomology.RegularSequence.GlobalSmulCenter
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic

/-!
# The external tensor product of homomorphisms

Let `X` and `Y` be schemes over `S`. The external tensor product of homomorphisms `φ` of
`𝒪_X`-modules and `ψ` of `𝒪_Y`-modules is the homomorphism `φ ⊠ ψ` on `X ×_S Y`.

## Main results

* `AlgebraicGeometry.externalTensorProductMap_id`,
  `AlgebraicGeometry.externalTensorProductMap_comp`: it is a functor in both variables.
* `AlgebraicGeometry.externalTensorProductMap_add_left`,
  `AlgebraicGeometry.externalTensorProductMap_add_right`: it is additive in both variables.
* `AlgebraicGeometry.externalTensorProductMap_smul_left`,
  `AlgebraicGeometry.externalTensorProductMap_smul_right`: for `S = Spec R` it is `R`-linear in both
  variables.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

noncomputable section

namespace AlgebraicGeometry

attribute [local implicit_reducible] Scheme.Modules

/-! ### Multiplication with a function -/

section GlobalScalar

open DCAG.RegularSequence (globalSmulCenter)

/-- Multiplication with a global function on the second factor of `𝒜 ⊗ ℬ` is multiplication with the
function on `𝒜 ⊗ ℬ`. -/
theorem tensorSheafMap_globalSmulCenter_right (Z : Scheme.{u}) (r : Γ(Z, ⊤))
    (A B : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)).map
        ((𝟙 A, (globalSmulCenter Z r).app B) : (_, _) ⟶ (_, _)))
      = (globalSmulCenter Z r).app
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj A).obj B) := by
  refine DCAG.SheafOfModules.OnSpace.tensor_hom_ext Z.toRingedSpace fun U a b ↦ ?_
  obtain ⟨U⟩ := U
  let : Module (Z.toRingedSpace.presheaf.obj (Opposite.op U))
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj A).obj B).val.obj (Opposite.op U)) :=
    DCAG.SheafOfModules.Tensor.ringSheafSectionModule
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩ (Opposite.op U) _
  refine (tensorSheafMap_app_toTensorSheafSection Z.toRingedSpace A B A B (𝟙 A)
    ((globalSmulCenter Z r).app B) U a b).trans ?_
  change toTensorSheafSection Z.toRingedSpace A B (Opposite.op U)
      (a ⊗ₜ[Z.presheaf.obj (Opposite.op U)] (Z.presheaf.map U.leTop.op r • b))
    = Z.presheaf.map U.leTop.op r •
        toTensorSheafSection Z.toRingedSpace A B (Opposite.op U)
          (a ⊗ₜ[Z.presheaf.obj (Opposite.op U)] b)
  rw [TensorProduct.tmul_smul]
  exact map_smul (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨Z.presheaf, Z.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := Z.presheaf) A.val B.val)).app (Opposite.op U)).hom _ _

/-- Multiplication with a global function on the first factor of `𝒜 ⊗ ℬ` is multiplication with the
function on `𝒜 ⊗ ℬ`. -/
theorem tensorSheafMap_globalSmulCenter_left (Z : Scheme.{u}) (r : Γ(Z, ⊤))
    (A B : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)).map
        (((globalSmulCenter Z r).app A, 𝟙 B) : (_, _) ⟶ (_, _)))
      = (globalSmulCenter Z r).app
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj A).obj B) := by
  refine DCAG.SheafOfModules.OnSpace.tensor_hom_ext Z.toRingedSpace fun U a b ↦ ?_
  obtain ⟨U⟩ := U
  let : Module (Z.toRingedSpace.presheaf.obj (Opposite.op U))
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj A).obj B).val.obj (Opposite.op U)) :=
    DCAG.SheafOfModules.Tensor.ringSheafSectionModule
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩ (Opposite.op U) _
  refine (tensorSheafMap_app_toTensorSheafSection Z.toRingedSpace A B A B
    ((globalSmulCenter Z r).app A) (𝟙 B) U a b).trans ?_
  change toTensorSheafSection Z.toRingedSpace A B (Opposite.op U)
      ((Z.presheaf.map U.leTop.op r • a) ⊗ₜ[Z.presheaf.obj (Opposite.op U)] b)
    = Z.presheaf.map U.leTop.op r •
        toTensorSheafSection Z.toRingedSpace A B (Opposite.op U)
          (a ⊗ₜ[Z.presheaf.obj (Opposite.op U)] b)
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  exact map_smul (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨Z.presheaf, Z.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := Z.presheaf) A.val B.val)).app (Opposite.op U)).hom _ _

end GlobalScalar

/-! ### Linearity of the tensor product -/

section Bilinear

open DCAG.RegularSequence (globalSmulCenter)

variable (R : Type u) [CommRing R] (W : Over (Spec (.of R)))

/-- The ring homomorphism `R ⟶ Γ(W, ⊤)` for a scheme `W` over `R`. -/
abbrev baseRingToGlobalSections : R →+* Γ(W.left, ⊤) :=
  ((forget₂ CommRingCat RingCat).map
    ((Scheme.ΓSpecIso (.of R)).inv ≫ W.hom.appTop)).hom

/-- On a scheme over `R` the tensor product of homomorphisms is `R`-linear in the first variable. -/
theorem tensorSheafMap_smul_left (c : R)
    {A B C D : SheafOfModules.{u} (structureSheafRing W.left.toRingedSpace)}
    (α : A ⟶ C) (β : B ⟶ D) :
    letI : Linear R (SheafOfModules.{u} (structureSheafRing W.left.toRingedSpace)) :=
      modulesLinear R W
    letI : Linear R (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨W.left.toRingedSpace.presheaf, W.left.toRingedSpace.IsSheaf⟩)) :=
      modulesLinear R W
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨W.left.toRingedSpace.presheaf, W.left.toRingedSpace.IsSheaf⟩)).map
              ((c • α, β) : (_, _) ⟶ (_, _)))
      = c • ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨W.left.toRingedSpace.presheaf, W.left.toRingedSpace.IsSheaf⟩)).map
              ((α, β) : (_, _) ⟶ (_, _))) := by
  let : Linear R (SheafOfModules.{u} (structureSheafRing W.left.toRingedSpace)) :=
    modulesLinear R W
  let : Linear R (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      ⟨W.left.toRingedSpace.presheaf, W.left.toRingedSpace.IsSheaf⟩)) :=
    modulesLinear R W
  have h := tensorSheafMap_comp_tensorSheafMap W.left.toRingedSpace
    ((globalSmulCenter W.left (baseRingToGlobalSections R W c)).app A) α (𝟙 B) β
  rw [Category.id_comp] at h
  exact h.symm.trans (congrArg (· ≫ _) (tensorSheafMap_globalSmulCenter_left W.left _ A B))

/-- On a scheme over `R` the tensor product of homomorphisms is `R`-linear in the second variable.
-/
theorem tensorSheafMap_smul_right (c : R)
    {A B C D : SheafOfModules.{u} (structureSheafRing W.left.toRingedSpace)}
    (α : A ⟶ C) (β : B ⟶ D) :
    letI : Linear R (SheafOfModules.{u} (structureSheafRing W.left.toRingedSpace)) :=
      modulesLinear R W
    letI : Linear R (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨W.left.toRingedSpace.presheaf, W.left.toRingedSpace.IsSheaf⟩)) :=
      modulesLinear R W
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨W.left.toRingedSpace.presheaf, W.left.toRingedSpace.IsSheaf⟩)).map
              ((α, c • β) : (_, _) ⟶ (_, _)))
      = c • ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨W.left.toRingedSpace.presheaf, W.left.toRingedSpace.IsSheaf⟩)).map
              ((α, β) : (_, _) ⟶ (_, _))) := by
  let : Linear R (SheafOfModules.{u} (structureSheafRing W.left.toRingedSpace)) :=
    modulesLinear R W
  let : Linear R (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      ⟨W.left.toRingedSpace.presheaf, W.left.toRingedSpace.IsSheaf⟩)) :=
    modulesLinear R W
  have h := tensorSheafMap_comp_tensorSheafMap W.left.toRingedSpace (𝟙 A) α
    ((globalSmulCenter W.left (baseRingToGlobalSections R W c)).app B) β
  rw [Category.id_comp] at h
  exact h.symm.trans (congrArg (· ≫ _) (tensorSheafMap_globalSmulCenter_right W.left _ A B))

end Bilinear

/-- The tensor product of homomorphisms of modules is additive in the first variable. -/
theorem tensorSheafMap_add_left (Z : Scheme.{u})
    {A B C D : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)}
    (α α' : A ⟶ C) (β : B ⟶ D) :
    let T := Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)
    T.map ((α + α', β) : (A, B) ⟶ (C, D)) =
      T.map ((α, β) : (A, B) ⟶ (C, D)) + T.map ((α', β) : (A, B) ⟶ (C, D)) := by
  simp only [Functor.uncurry_obj_map, Functor.map_add, NatTrans.app_add, Preadditive.add_comp]

/-- The tensor product of homomorphisms of modules is additive in the second variable. -/
theorem tensorSheafMap_add_right (Z : Scheme.{u})
    {A B C D : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)}
    (α : A ⟶ C) (β β' : B ⟶ D) :
    let T := Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)
    T.map ((α, β + β') : (A, B) ⟶ (C, D)) =
      T.map ((α, β) : (A, B) ⟶ (C, D)) + T.map ((α, β') : (A, B) ⟶ (C, D)) := by
  have : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩).obj C).Additive :=
    DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive _ _
  simp only [Functor.uncurry_obj_map, Functor.map_add, Preadditive.comp_add]

/-- Equal homomorphisms have equal external tensor products of their inverse images. -/
private theorem externalTensorProductMap_eq_of_eq {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {E E' : X.Modules} {G G' : Y.Modules} (φ : E ⟶ E') (ψ : G ⟶ G')
    {a : (Scheme.Modules.pullback (pullback.fst f g)).obj E ⟶
      (Scheme.Modules.pullback (pullback.fst f g)).obj E'}
    {b : (Scheme.Modules.pullback (pullback.snd f g)).obj G ⟶
      (Scheme.Modules.pullback (pullback.snd f g)).obj G'}
    (ha : (Scheme.Modules.pullback (pullback.fst f g)).map φ = a)
    (hb : (Scheme.Modules.pullback (pullback.snd f g)).map ψ = b) :
    externalTensorProductMap f g φ ψ =
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨(pullback f g).toRingedSpace.presheaf, (pullback f g).toRingedSpace.IsSheaf⟩)).map
          ((a, b) : (_, _) ⟶ (_, _)) := by
  subst ha hb
  rfl

/-! ### Linearity of the external tensor product -/

section ExternalBilinear

variable (R : Type u) [CommRing R] (X Y : Over (Spec (.of R)))

/-- The scheme `X ×_R Y` over `R`. -/
abbrev externalTensorOver : Over (Spec (.of R)) :=
  Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)

/-- The projection `X ×_R Y ⟶ X` over `R`. -/
def externalTensorOverFst : externalTensorOver R X Y ⟶ X :=
  Over.homMk (pullback.fst X.hom Y.hom)

/-- The projection `X ×_R Y ⟶ Y` over `R`. -/
def externalTensorOverSnd : externalTensorOver R X Y ⟶ Y :=
  Over.homMk (pullback.snd X.hom Y.hom) pullback.condition.symm

/-- For schemes over `R` the external tensor product of homomorphisms is `R`-linear in the first
variable. -/
theorem externalTensorProductMap_smul_left (c : R) {E E' : X.left.Modules}
    {G G' : Y.left.Modules} (φ : E ⟶ E') (ψ : G ⟶ G') :
    letI : Linear R X.left.Modules := modulesLinear R X
    letI : Linear R (pullback X.hom Y.hom).Modules :=
      modulesLinear R (externalTensorOver R X Y)
    externalTensorProductMap X.hom Y.hom (c • φ) ψ
      = c • externalTensorProductMap X.hom Y.hom φ ψ := by
  let : Linear R X.left.Modules := modulesLinear R X
  let : Linear R (pullback X.hom Y.hom).Modules :=
    modulesLinear R (externalTensorOver R X Y)
  have : (Scheme.Modules.pullback (pullback.fst X.hom Y.hom)).Linear R :=
    over_pullback_linear R (externalTensorOverFst R X Y)
  have h := (Scheme.Modules.pullback (pullback.fst X.hom Y.hom)).map_smul c φ
  exact (externalTensorProductMap_eq_of_eq X.hom Y.hom (c • φ) ψ h rfl).trans
    (tensorSheafMap_smul_left R (externalTensorOver R X Y) c
      ((Scheme.Modules.pullback (pullback.fst X.hom Y.hom)).map φ)
      ((Scheme.Modules.pullback (pullback.snd X.hom Y.hom)).map ψ))

/-- For schemes over `R` the external tensor product of homomorphisms is `R`-linear in the second
variable. -/
theorem externalTensorProductMap_smul_right (c : R) {E E' : X.left.Modules}
    {G G' : Y.left.Modules} (φ : E ⟶ E') (ψ : G ⟶ G') :
    letI : Linear R Y.left.Modules := modulesLinear R Y
    letI : Linear R (pullback X.hom Y.hom).Modules :=
      modulesLinear R (externalTensorOver R X Y)
    externalTensorProductMap X.hom Y.hom φ (c • ψ)
      = c • externalTensorProductMap X.hom Y.hom φ ψ := by
  let : Linear R Y.left.Modules := modulesLinear R Y
  let : Linear R (pullback X.hom Y.hom).Modules :=
    modulesLinear R (externalTensorOver R X Y)
  have : (Scheme.Modules.pullback (pullback.snd X.hom Y.hom)).Linear R :=
    over_pullback_linear R (externalTensorOverSnd R X Y)
  have h := (Scheme.Modules.pullback (pullback.snd X.hom Y.hom)).map_smul c ψ
  exact (externalTensorProductMap_eq_of_eq X.hom Y.hom φ (c • ψ) rfl h).trans
    (tensorSheafMap_smul_right R (externalTensorOver R X Y) c
      ((Scheme.Modules.pullback (pullback.fst X.hom Y.hom)).map φ)
      ((Scheme.Modules.pullback (pullback.snd X.hom Y.hom)).map ψ))

end ExternalBilinear

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The external tensor product of identities is the identity. -/
theorem externalTensorProductMap_id (E : X.Modules) (G : Y.Modules) :
    externalTensorProductMap f g (𝟙 E) (𝟙 G) = 𝟙 (externalTensorProduct f g E G) :=
  (Functor.prod (Scheme.Modules.pullback (pullback.fst f g))
    (Scheme.Modules.pullback (pullback.snd f g)) ⋙
      Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨(pullback f g).toRingedSpace.presheaf,
          (pullback f g).toRingedSpace.IsSheaf⟩)).map_id (E, G)

/-- The external tensor product of homomorphisms is compatible with composition. -/
theorem externalTensorProductMap_comp {E₁ E₂ E₃ : X.Modules} {G₁ G₂ G₃ : Y.Modules}
    (a : E₁ ⟶ E₂) (b : E₂ ⟶ E₃) (c : G₁ ⟶ G₂) (d : G₂ ⟶ G₃) :
    externalTensorProductMap f g a c ≫ externalTensorProductMap f g b d
      = externalTensorProductMap f g (a ≫ b) (c ≫ d) :=
  ((Functor.prod (Scheme.Modules.pullback (pullback.fst f g))
    (Scheme.Modules.pullback (pullback.snd f g)) ⋙
      Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨(pullback f g).toRingedSpace.presheaf,
          (pullback f g).toRingedSpace.IsSheaf⟩)).map_comp
        ((a, c) : (E₁, G₁) ⟶ (E₂, G₂))
        ((b, d) : (E₂, G₂) ⟶ (E₃, G₃))).symm

/-- The external tensor product of homomorphisms is additive in the first variable. -/
theorem externalTensorProductMap_add_left {E E' : X.Modules} {G G' : Y.Modules}
    (φ φ' : E ⟶ E') (ψ : G ⟶ G') :
    externalTensorProductMap f g (φ + φ') ψ
      = externalTensorProductMap f g φ ψ + externalTensorProductMap f g φ' ψ :=
  (externalTensorProductMap_eq_of_eq f g (φ + φ') ψ (Functor.map_add _) rfl).trans
    (tensorSheafMap_add_left (pullback f g)
      ((Scheme.Modules.pullback (pullback.fst f g)).map φ)
      ((Scheme.Modules.pullback (pullback.fst f g)).map φ')
      ((Scheme.Modules.pullback (pullback.snd f g)).map ψ))

/-- The external tensor product of homomorphisms is additive in the second variable. -/
theorem externalTensorProductMap_add_right {E E' : X.Modules} {G G' : Y.Modules}
    (φ : E ⟶ E') (ψ ψ' : G ⟶ G') :
    externalTensorProductMap f g φ (ψ + ψ')
      = externalTensorProductMap f g φ ψ + externalTensorProductMap f g φ ψ' :=
  (externalTensorProductMap_eq_of_eq f g φ (ψ + ψ') rfl (Functor.map_add _)).trans
    (tensorSheafMap_add_right (pullback f g)
      ((Scheme.Modules.pullback (pullback.fst f g)).map φ)
      ((Scheme.Modules.pullback (pullback.snd f g)).map ψ)
      ((Scheme.Modules.pullback (pullback.snd f g)).map ψ'))

/-- The external tensor product of zero homomorphisms is zero. -/
theorem externalTensorProductMap_zero_zero {E E' : X.Modules} {G G' : Y.Modules} :
    externalTensorProductMap f g (0 : E ⟶ E') (0 : G ⟶ G') = 0 := by
  have h := externalTensorProductMap_add_left f g (0 : E ⟶ E') 0 (0 : G ⟶ G')
  rwa [add_zero, left_eq_add] at h

end AlgebraicGeometry

end

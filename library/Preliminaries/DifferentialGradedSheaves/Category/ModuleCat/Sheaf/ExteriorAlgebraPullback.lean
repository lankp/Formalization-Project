/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorAlgebraPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Tags.StacksAttribute

/-!
# Pullback and the exterior algebra of a sheaf of modules

Let `f : X ⟶ Y` be a morphism of ringed sites and let `F` be a sheaf of `O_Y`-modules. The exterior
algebra of `F` is the initial sheaf of graded algebras `A` with a morphism `F ⟶ A¹` whose values
have square zero. The direct image of a sheaf of graded algebras on `X` is a sheaf of graded
algebras on `Y`, so that the universal property and the adjunction give a morphism
`f^* ⋀(F) ⟶ ⋀(f^*F)`. It is the only morphism that is compatible with the multiplications, the units
and the generators.

## Main definitions

* `SheafOfModules.GradedAlgebra.UnitalHom`: homomorphisms of sheaves of graded algebras that
  preserve the unit
* `SheafOfModules.GradedAlgebra.SquareZero`: the condition that the values of `M ⟶ A¹` have square
  zero
* `SheafOfModules.GradedAlgebra.IsUniversal`: the universal property for a condition `P` on
  morphisms `M ⟶ A¹`
* `SheafOfModules.GradedAlgebra.IsExteriorAlgebra`: the universal property of the exterior algebra
* `SheafOfModules.GradedAlgebra.pushforward`: the direct image of a sheaf of graded algebras
* `SheafOfModules.GradedAlgebra.pullbackComparison`,
  `SheafOfModules.GradedAlgebra.pullbackComparisonSigma`: the morphism `f^* ⋀(F) ⟶ ⋀(f^*F)` in each
  degree and on direct sums

## Main results

* `SheafOfModules.GradedAlgebra.IsUniversal.pieceIso`: two algebras with the same universal property
  are isomorphic
* `SheafOfModules.GradedAlgebra.pullbackComparison_mul`,
  `SheafOfModules.GradedAlgebra.pullbackComparison_one`,
  `SheafOfModules.GradedAlgebra.pullbackComparison_generator`: the comparison morphism is compatible
  with the multiplications, the units and the generators

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t a v₁ v₂ u₁ u₂

namespace SheafOfModules.GradedAlgebra

section Defs

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{t}}

/-- A unital homomorphism of sheaves of graded algebras. -/
@[stacks 0FQW "unital homomorphisms of sheaves of graded algebras"]
structure UnitalHom (A B : GradedAlgebra.{t, a} R) where
  /-- The morphism of sheaves of modules in each degree. -/
  app (n : ℤ) : A.piece n ⟶ B.piece n
  /-- Products of homogeneous local sections are preserved. -/
  map_mul (i j : ℤ) (U : Cᵒᵖ) (x : (A.piece i).val.obj U) (y : (A.piece j).val.obj U) :
    (app (i + j)).val.app U ((A.mul i j).app U x y) =
      (B.mul i j).app U ((app i).val.app U x) ((app j).val.app U y)
  /-- The degree-zero unit is preserved. -/
  map_one (U : Cᵒᵖ) : (app 0).val.app U (A.one.eval U) = B.one.eval U

namespace UnitalHom

variable {A B D : GradedAlgebra.{t, a} R}

/-- Two unital homomorphisms agree as soon as all their homogeneous components do. -/
@[ext]
theorem ext {g h : UnitalHom A B} (hgh : ∀ n, g.app n = h.app n) : g = h := by
  cases g; cases h; congr; funext n; exact hgh n

/-- The identity unital homomorphism. -/
def id (A : GradedAlgebra.{t, a} R) : UnitalHom A A where
  app _ := 𝟙 _
  map_mul _ _ _ _ _ := rfl
  map_one _ := rfl

/-- Composition of unital homomorphisms. -/
def comp (g : UnitalHom A B) (h : UnitalHom B D) : UnitalHom A D where
  app n := g.app n ≫ h.app n
  map_mul i j U x y := by
    change (h.app (i + j)).val.app U ((g.app (i + j)).val.app U _) = _
    rw [g.map_mul]
    exact h.map_mul ..
  map_one U := by
    change (h.app 0).val.app U ((g.app 0).val.app U _) = _
    rw [g.map_one, h.map_one]

/-- Each homogeneous component of the identity unital homomorphism is the identity. -/
@[simp] theorem id_app (A : GradedAlgebra.{t, a} R) (n : ℤ) : (id A).app n = 𝟙 _ := rfl

/-- Each homogeneous component of a composite is the composite of the components. -/
@[simp] theorem comp_app (g : UnitalHom A B) (h : UnitalHom B D) (n : ℤ) :
    (g.comp h).app n = g.app n ≫ h.app n := rfl

end UnitalHom

variable {M : SheafOfModules.{a} R}

/-- A degree-one generator has square zero if every local section of `M` has square zero
in the algebra. -/
def SquareZero {A : GradedAlgebra.{t, a} R} (ι : M ⟶ A.piece 1) : Prop :=
  ∀ (U : Cᵒᵖ) (s : M.val.obj U),
    (A.mul 1 1).app U (ι.val.app U s) (ι.val.app U s) = 0

/-- The sheaf of graded algebras `A` with the morphism `ι : M ⟶ A¹` is universal for the condition
`P`: the morphism `ι` satisfies `P`, and every morphism `M ⟶ B¹` that satisfies `P` is the composite
of `ι` with a unique unital homomorphism `A ⟶ B`. -/
def IsUniversal (P : ∀ B : GradedAlgebra.{t, a} R, (M ⟶ B.piece 1) → Prop)
    (A : GradedAlgebra.{t, a} R) (ι : M ⟶ A.piece 1) : Prop :=
  P A ι ∧
    ∀ (B : GradedAlgebra.{t, a} R) (κ : M ⟶ B.piece 1), P B κ →
      ∃! g : UnitalHom A B, ι ≫ g.app 1 = κ

namespace IsUniversal

variable {P : ∀ B : GradedAlgebra.{t, a} R, (M ⟶ B.piece 1) → Prop}
  {A B : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1} {κ : M ⟶ B.piece 1}

/-- The unique unital homomorphism out of a universal graded algebra extending a given
generator. -/
noncomputable def desc (hA : IsUniversal P A ι) (B : GradedAlgebra.{t, a} R)
    (κ : M ⟶ B.piece 1) (hκ : P B κ) : UnitalHom A B :=
  (hA.2 B κ hκ).choose

/-- The homomorphism `desc` out of a universal graded algebra extends the given generator. -/
theorem desc_extends (hA : IsUniversal P A ι) (B : GradedAlgebra.{t, a} R)
    (κ : M ⟶ B.piece 1) (hκ : P B κ) : ι ≫ (hA.desc B κ hκ).app 1 = κ :=
  (hA.2 B κ hκ).choose_spec.1

/-- A unital homomorphism out of a universal graded algebra extending a given generator is
`desc`. -/
theorem desc_unique (hA : IsUniversal P A ι) (B : GradedAlgebra.{t, a} R)
    (κ : M ⟶ B.piece 1) (hκ : P B κ) {g : UnitalHom A B} (hg : ι ≫ g.app 1 = κ) :
    g = hA.desc B κ hκ :=
  (hA.2 B κ hκ).choose_spec.2 g hg

/-- Any two unital homomorphisms out of a universal graded algebra that agree on the generator
are equal. -/
theorem hom_ext (hA : IsUniversal P A ι) {g h : UnitalHom A B} (hκ : P B κ)
    (hg : ι ≫ g.app 1 = κ) (hh : ι ≫ h.app 1 = κ) : g = h :=
  (hA.desc_unique B κ hκ hg).trans (hA.desc_unique B κ hκ hh).symm

/-- A unital endomorphism of a universal graded algebra fixing the generator is the identity. -/
theorem eq_id (hA : IsUniversal P A ι) {g : UnitalHom A A} (hg : ι ≫ g.app 1 = ι) :
    g = UnitalHom.id A :=
  (hA.2 A ι hA.1).unique hg (by simp)

/-- If `A` and `B` are universal for the same condition, then the homomorphisms `A ⟶ B` and `B ⟶ A`
are inverse to each other. -/
theorem descIsIso (hA : IsUniversal P A ι) (hB : IsUniversal P B κ) :
    (hA.desc B κ hB.1).comp (hB.desc A ι hA.1) = UnitalHom.id A ∧
      (hB.desc A ι hA.1).comp (hA.desc B κ hB.1) = UnitalHom.id B := by
  refine ⟨hA.eq_id ?_, hB.eq_id ?_⟩
  · rw [UnitalHom.comp_app, ← Category.assoc, hA.desc_extends, hB.desc_extends]
  · rw [UnitalHom.comp_app, ← Category.assoc, hB.desc_extends, hA.desc_extends]

/-- Two graded algebras universal for the same property are canonically isomorphic in every
degree. -/
noncomputable def pieceIso (hA : IsUniversal P A ι) (hB : IsUniversal P B κ) (n : ℤ) :
    A.piece n ≅ B.piece n where
  hom := (hA.desc B κ hB.1).app n
  inv := (hB.desc A ι hA.1).app n
  hom_inv_id := by
    simpa using congrArg (fun g : UnitalHom A A ↦ g.app n) (hA.descIsIso hB).1
  inv_hom_id := by
    simpa using congrArg (fun g : UnitalHom B B ↦ g.app n) (hA.descIsIso hB).2

/-- The forward map of `pieceIso` is the comparison homomorphism in that degree. -/
@[simp] theorem pieceIso_hom (hA : IsUniversal P A ι) (hB : IsUniversal P B κ) (n : ℤ) :
    (hA.pieceIso hB n).hom = (hA.desc B κ hB.1).app n := rfl

/-- The inverse of `pieceIso` is the comparison homomorphism the other way in that degree. -/
@[simp] theorem pieceIso_inv (hA : IsUniversal P A ι) (hB : IsUniversal P B κ) (n : ℤ) :
    (hA.pieceIso hB n).inv = (hB.desc A ι hA.1).app n := rfl

/-- The canonical isomorphism between two graded algebras universal for the same property
carries one generator to the other. -/
theorem pieceIso_generator (hA : IsUniversal P A ι) (hB : IsUniversal P B κ) :
    ι ≫ (hA.pieceIso hB 1).hom = κ :=
  hA.desc_extends B κ hB.1

/-- The canonical isomorphism is multiplicative on homogeneous local sections. -/
theorem pieceIso_mul (hA : IsUniversal P A ι) (hB : IsUniversal P B κ) (i j : ℤ) (U : Cᵒᵖ)
    (x : (A.piece i).val.obj U) (y : (A.piece j).val.obj U) :
    ((hA.pieceIso hB (i + j)).hom).val.app U ((A.mul i j).app U x y) =
      (B.mul i j).app U (((hA.pieceIso hB i).hom).val.app U x)
        (((hA.pieceIso hB j).hom).val.app U y) :=
  (hA.desc B κ hB.1).map_mul i j U x y

/-- The canonical isomorphism carries the unit to the unit. -/
theorem pieceIso_one (hA : IsUniversal P A ι) (hB : IsUniversal P B κ) (U : Cᵒᵖ) :
    ((hA.pieceIso hB 0).hom).val.app U (A.one.eval U) = B.one.eval U :=
  (hA.desc B κ hB.1).map_one U

end IsUniversal

/-- The sheaf of graded algebras `A` with the morphism `ι : M ⟶ A¹` is the exterior algebra of `M`:
it is universal for the morphisms whose values have square zero. -/
def IsExteriorAlgebra (A : GradedAlgebra.{t, a} R) (ι : M ⟶ A.piece 1) : Prop :=
  IsUniversal (fun _ κ ↦ SquareZero κ) A ι

namespace IsExteriorAlgebra

variable {A B : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1} {κ : M ⟶ B.piece 1}

/-- The unique unital homomorphism out of an exterior algebra extending its generator. -/
noncomputable def desc (hA : IsExteriorAlgebra A ι) (B : GradedAlgebra.{t, a} R)
    (κ : M ⟶ B.piece 1) (hκ : SquareZero κ) : UnitalHom A B :=
  IsUniversal.desc hA B κ hκ

/-- The homomorphism `desc` out of an exterior algebra extends the given generator. -/
theorem desc_extends (hA : IsExteriorAlgebra A ι) (B : GradedAlgebra.{t, a} R)
    (κ : M ⟶ B.piece 1) (hκ : SquareZero κ) : ι ≫ (hA.desc B κ hκ).app 1 = κ :=
  IsUniversal.desc_extends hA B κ hκ

/-- A unital homomorphism out of an exterior algebra extending a square-zero generator is
`desc`. -/
theorem desc_unique (hA : IsExteriorAlgebra A ι) (B : GradedAlgebra.{t, a} R)
    (κ : M ⟶ B.piece 1) (hκ : SquareZero κ) {g : UnitalHom A B} (hg : ι ≫ g.app 1 = κ) :
    g = hA.desc B κ hκ :=
  IsUniversal.desc_unique hA B κ hκ hg

/-- A unital endomorphism of an exterior algebra that fixes the generator is the identity. -/
theorem eq_id (hA : IsExteriorAlgebra A ι) {g : UnitalHom A A} (hg : ι ≫ g.app 1 = ι) :
    g = UnitalHom.id A :=
  IsUniversal.eq_id hA hg

/-- Any two exterior algebras of the same sheaf of modules are isomorphic in every degree,
by the comparison homomorphism determined by the generators. -/
noncomputable def pieceIso (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ) (n : ℤ) :
    A.piece n ≅ B.piece n :=
  IsUniversal.pieceIso hA hB n

/-- The forward map of `pieceIso` is the comparison homomorphism in that degree. -/
@[simp] theorem pieceIso_hom (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ) (n : ℤ) :
    (hA.pieceIso hB n).hom = (hA.desc B κ hB.1).app n := rfl

/-- The canonical isomorphism between two exterior algebras carries one generator to the
other. -/
theorem pieceIso_generator (hA : IsExteriorAlgebra A ι) (hB : IsExteriorAlgebra B κ) :
    ι ≫ (hA.pieceIso hB 1).hom = κ :=
  IsUniversal.pieceIso_generator hA hB

end IsExteriorAlgebra

end Defs

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {G : C ⥤ D}
  [G.IsContinuous J K] {S : Sheaf J RingCat.{t}} {R : Sheaf K RingCat.{t}}
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{t} J K).obj R)

/-- The pushforward of a sheaf of graded algebras along a continuous functor and a morphism
of sheaves of rings: the degreewise pushforward, with multiplication and unit taken over the
image opens. -/
noncomputable def pushforward (A : GradedAlgebra.{t, a} R) : GradedAlgebra.{t, a} S where
  piece n := (SheafOfModules.pushforward.{a} φ).obj (A.piece n)
  mul i j :=
    { app U := (A.mul i j).app (G.op.obj U)
      map_smul_left U r x y := (A.mul i j).map_smul_left (G.op.obj U) (φ.hom.app U r) x y
      map_smul_right U r x y := (A.mul i j).map_smul_right (G.op.obj U) (φ.hom.app U r) x y
      naturality f x y := (A.mul i j).naturality (G.op.map f) x y }
  one := PresheafOfModules.sectionsMk (fun U ↦ A.one.eval (G.op.obj U))
    (by intro _ _ f; exact PresheafOfModules.sections_property A.one (G.op.map f))
  mul_assoc i j k U x y z := A.mul_assoc i j k (G.op.obj U) x y z
  one_mul i U x := A.one_mul i (G.op.obj U) x
  mul_one i U x := A.mul_one i (G.op.obj U) x

/-- The homogeneous pieces of the pushforward are the pushforwards of the pieces. -/
@[simp] theorem pushforward_piece (A : GradedAlgebra.{t, a} R) (n : ℤ) :
    (pushforward φ A).piece n = (SheafOfModules.pushforward.{a} φ).obj (A.piece n) := rfl

/-- Multiplication in the pushforward is multiplication over the image open. -/
@[simp] theorem pushforward_mul_app (A : GradedAlgebra.{t, a} R) (i j : ℤ) (U : Cᵒᵖ) :
    ((pushforward φ A).mul i j).app U = (A.mul i j).app (G.op.obj U) := rfl

/-- The unit of the pushforward is the unit over the image open. -/
@[simp] theorem pushforward_one_eval (A : GradedAlgebra.{t, a} R) (U : Cᵒᵖ) :
    (pushforward φ A).one.eval U = A.one.eval (G.op.obj U) := rfl

end Pushforward

section RingedSpace

open AlgebraicGeometry TopologicalSpace RingedSpaceModuleAdjunction

universe u

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Pullback of sheaves of modules along a morphism of ringed spaces is a left adjoint. -/
instance modulePullback_isLeftAdjoint : (modulePullback f).IsLeftAdjoint :=
  (modulePullbackPushforwardAdjunction f).isLeftAdjoint

/-- The adjoint transpose of a morphism out of a pullback is the composite of the
pullback-adjunction unit with the pushforward of that morphism, on local sections. -/
theorem homEquiv_val_app {M : SheafOfModules.{u} (structureSheafRing Y)}
    {N : SheafOfModules.{u} (structureSheafRing X)} (h : (modulePullback f).obj M ⟶ N)
    (U : (Opens Y.carrier)ᵒᵖ) (x : M.val.obj U) :
    (((modulePullbackPushforwardAdjunction f).homEquiv M N) h).val.app U x =
      h.val.app ((opensMap f).op.obj U)
        (((modulePullbackPushforwardAdjunction f).unit.app M).val.app U x) := by
  rfl

/-- The adjoint transpose of a morphism out of a pullback, evaluated on the pullback-unit
image of a local section. -/
theorem homEquiv_symm_val_app_unit {M : SheafOfModules.{u} (structureSheafRing Y)}
    {N : SheafOfModules.{u} (structureSheafRing X)} (h : M ⟶ (modulePushforward f).obj N)
    (U : (Opens Y.carrier)ᵒᵖ) (x : M.val.obj U) :
    (((modulePullbackPushforwardAdjunction f).homEquiv M N).symm h).val.app
        ((opensMap f).op.obj U)
        (((modulePullbackPushforwardAdjunction f).unit.app M).val.app U x) =
      h.val.app U x := by
  conv_rhs => rw [← ((modulePullbackPushforwardAdjunction f).homEquiv M N).apply_symm_apply h]
  rfl

variable {F : SheafOfModules.{u} (structureSheafRing Y)}
  {A : GradedAlgebra.{u, u} (structureSheafRing Y)} {ι : F ⟶ A.piece 1}
  {B : GradedAlgebra.{u, u} (structureSheafRing X)}
  {κ : (modulePullback f).obj F ⟶ B.piece 1}

/-- The pushforward of a sheaf of graded algebras along a morphism of ringed spaces. -/
noncomputable abbrev pushforwardRingedSpace (B : GradedAlgebra.{u, u} (structureSheafRing X)) :
    GradedAlgebra.{u, u} (structureSheafRing Y) :=
  pushforward (structureSheafHom f) B

/-- The degree-one generator of the pushforward algebra obtained from a degree-one generator
of a pullback, by adjunction. -/
noncomputable def pushforwardGenerator (κ : (modulePullback f).obj F ⟶ B.piece 1) :
    F ⟶ (pushforwardRingedSpace f B).piece 1 :=
  (modulePullbackPushforwardAdjunction f).homEquiv F (B.piece 1) κ

/-- On local sections, the pushed-forward generator is the generator applied to the image of
the section under the pullback-adjunction unit. -/
theorem pushforwardGenerator_val_app (κ : (modulePullback f).obj F ⟶ B.piece 1)
    (U : (Opens Y.carrier)ᵒᵖ) (x : F.val.obj U) :
    (pushforwardGenerator f κ).val.app U x =
      κ.val.app ((opensMap f).op.obj U)
        (((modulePullbackPushforwardAdjunction f).unit.app F).val.app U x) :=
  homEquiv_val_app f κ U x

/-- A square-zero degree-one generator of a graded algebra on `X` pushes forward to a
square-zero degree-one generator of the pushforward algebra on `Y`. -/
theorem squareZero_pushforwardGenerator (hκ : SquareZero κ) :
    SquareZero (pushforwardGenerator f κ) := by
  intro U x
  rw [pushforwardGenerator_val_app]
  exact hκ ((opensMap f).op.obj U) _

variable (hA : IsExteriorAlgebra A ι) (hκ : SquareZero κ)

/-- The unique unital homomorphism from the exterior algebra of `F` on `Y` to the pushforward
of a graded algebra on `X` with a square-zero generator of `f⁻¹F`. -/
noncomputable def pushforwardDesc : UnitalHom A (pushforwardRingedSpace f B) :=
  hA.desc _ (pushforwardGenerator f κ) (squareZero_pushforwardGenerator f hκ)

/-- The morphism `f^* ⋀ⁿ(F) ⟶ ⋀ⁿ(f^*F)`: the transpose of the homomorphism `⋀(F) ⟶ f_* ⋀(f^*F)`
given by the universal property. -/
noncomputable def pullbackComparison (n : ℤ) :
    (modulePullback f).obj (A.piece n) ⟶ B.piece n :=
  ((modulePullbackPushforwardAdjunction f).homEquiv (A.piece n) (B.piece n)).symm
    ((pushforwardDesc f hA hκ).app n)

/-- The comparison morphism computes the chosen unital homomorphism on pulled-back sections. -/
theorem pullbackComparison_unit (n : ℤ) (U : (Opens Y.carrier)ᵒᵖ)
    (x : (A.piece n).val.obj U) :
    (pullbackComparison f hA hκ n).val.app ((opensMap f).op.obj U)
        (((modulePullbackPushforwardAdjunction f).unit.app (A.piece n)).val.app U x) =
      ((pushforwardDesc f hA hκ).app n).val.app U x :=
  homEquiv_symm_val_app_unit f _ U x

/-- The comparison morphism is multiplicative on pulled-back sections. -/
theorem pullbackComparison_mul (i j : ℤ) (U : (Opens Y.carrier)ᵒᵖ)
    (a : (A.piece i).val.obj U) (b : (A.piece j).val.obj U) :
    (pullbackComparison f hA hκ (i + j)).val.app ((opensMap f).op.obj U)
        (((modulePullbackPushforwardAdjunction f).unit.app (A.piece (i + j))).val.app U
          ((A.mul i j).app U a b)) =
      (B.mul i j).app ((opensMap f).op.obj U)
        ((pullbackComparison f hA hκ i).val.app ((opensMap f).op.obj U)
          (((modulePullbackPushforwardAdjunction f).unit.app (A.piece i)).val.app U a))
        ((pullbackComparison f hA hκ j).val.app ((opensMap f).op.obj U)
          (((modulePullbackPushforwardAdjunction f).unit.app (A.piece j)).val.app U b)) := by
  rw [pullbackComparison_unit, pullbackComparison_unit, pullbackComparison_unit]
  exact (pushforwardDesc f hA hκ).map_mul i j U a b

/-- The comparison morphism carries the pulled-back unit to the unit. -/
theorem pullbackComparison_one (U : (Opens Y.carrier)ᵒᵖ) :
    (pullbackComparison f hA hκ 0).val.app ((opensMap f).op.obj U)
        (((modulePullbackPushforwardAdjunction f).unit.app (A.piece 0)).val.app U
          (A.one.eval U)) =
      B.one.eval ((opensMap f).op.obj U) := by
  rw [pullbackComparison_unit]
  exact (pushforwardDesc f hA hκ).map_one U

/-- The comparison morphism carries the pulled-back degree-one generator to the degree-one
generator of the pullback. -/
theorem pullbackComparison_generator (U : (Opens Y.carrier)ᵒᵖ) (s : F.val.obj U) :
    (pullbackComparison f hA hκ 1).val.app ((opensMap f).op.obj U)
        (((modulePullbackPushforwardAdjunction f).unit.app (A.piece 1)).val.app U
          (ι.val.app U s)) =
      κ.val.app ((opensMap f).op.obj U)
        (((modulePullbackPushforwardAdjunction f).unit.app F).val.app U s) := by
  rw [pullbackComparison_unit, ← pushforwardGenerator_val_app]
  exact congrArg (fun h : F ⟶ (pushforwardRingedSpace f B).piece 1 ↦ h.val.app U s)
    (hA.desc_extends _ (pushforwardGenerator f κ) (squareZero_pushforwardGenerator f hκ))

/-- The comparison on the underlying direct-sum sheaves: the pullback of the direct sum of the
homogeneous pieces maps to the direct sum of the homogeneous pieces of the pullback. -/
noncomputable def pullbackComparisonSigma :
    (modulePullback f).obj (∐ fun n : ℕ ↦ A.piece (n : ℤ)) ⟶ ∐ fun n : ℕ ↦ B.piece (n : ℤ) :=
  (PreservesCoproduct.iso (modulePullback f) fun n : ℕ ↦ A.piece (n : ℤ)).hom ≫
    Limits.Sigma.map fun n : ℕ ↦ pullbackComparison f hA hκ (n : ℤ)

/-- The direct-sum comparison restricts on each homogeneous summand to the degreewise
comparison. -/
theorem pullbackComparisonSigma_ι (n : ℕ) :
    (modulePullback f).map (Sigma.ι (fun m : ℕ ↦ A.piece (m : ℤ)) n) ≫
        pullbackComparisonSigma f hA hκ =
      pullbackComparison f hA hκ (n : ℤ) ≫ Sigma.ι (fun m : ℕ ↦ B.piece (m : ℤ)) n := by
  have h : (modulePullback f).map (Sigma.ι (fun m : ℕ ↦ A.piece (m : ℤ)) n) ≫
        (PreservesCoproduct.iso (modulePullback f) fun m : ℕ ↦ A.piece (m : ℤ)).hom =
      Sigma.ι (fun m : ℕ ↦ (modulePullback f).obj (A.piece (m : ℤ))) n :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (isColimitOfHasCoproductOfPreservesColimit (modulePullback f) fun m : ℕ ↦ A.piece (m : ℤ))
      (colimit.isColimit _) (Discrete.mk n)
  rw [pullbackComparisonSigma, ← Category.assoc, h, Limits.Sigma.ι_map]

/-- If the comparison is invertible in every nonnegative degree, so is the comparison of the
underlying direct-sum sheaves. -/
theorem isIso_pullbackComparisonSigma
    (h : ∀ n : ℕ, IsIso (pullbackComparison f hA hκ (n : ℤ))) :
    IsIso (pullbackComparisonSigma f hA hκ) := by
  rw [pullbackComparisonSigma]
  have := h
  infer_instance

end RingedSpace

end SheafOfModules.GradedAlgebra

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackAlgebraIso
public import Preliminaries.Tags.StacksAttribute

/-!
# The pullback of modules on ringed spaces is monoidal

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace PresheafOfModules

open scoped TensorProduct

universe u

namespace DCAG.PullbackTensorCoherence

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

section Sections

variable (Z : RingedSpace.{u, u})

/-- The section `a ⊗ b` of the tensor product sheaf. -/
noncomputable def tmul (A B : SheafOfModules.{u} (structureRingSheaf Z))
    (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) : (A ⊗ B).val.obj U :=
  (tensorSheafUnit A B).app U (a ⊗ₜ b)

variable {Z}
variable {A B D Q : SheafOfModules.{u} (structureRingSheaf Z)}

/-- Two morphisms from `A ⊗ B` that agree on the `a ⊗ b` are equal. -/
theorem tensor_hom_ext {φ ψ : A ⊗ B ⟶ Q}
    (h : ∀ (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U),
      φ.val.app U (tmul Z A B U a b) = ψ.val.app U (tmul Z A B U a b)) :
    φ = ψ :=
  PresheafOfModules.tensorSheaf_hom_ext (Osharp := Z.sheaf) (F := A) (G := B) (Q := Q) h

/-- The inverse of an isomorphism undoes it on sections. -/
theorem inv_val_app_apply {M N : SheafOfModules.{u} (structureRingSheaf Z)} (θ : M ⟶ N)
    [IsIso θ] (U : (Opens Z.carrier)ᵒᵖ) (x : M.val.obj U) :
    (inv θ).val.app U (θ.val.app U x) = x :=
  SheafOfModules.iso_inv_hom_app_apply (asIso θ) U x

/-- An isomorphism undoes its inverse on sections. -/
theorem val_app_inv_val_app {M N : SheafOfModules.{u} (structureRingSheaf Z)} (θ : M ⟶ N)
    [IsIso θ] (U : (Opens Z.carrier)ᵒᵖ) (y : N.val.obj U) :
    θ.val.app U ((inv θ).val.app U y) = y :=
  DCAG.SheafOfModules.hom_val_app_inv_val_app (asIso θ) U y

/-- `u ⊗ B` sends `a ⊗ b` to `u(a) ⊗ b`. -/
theorem whiskerRight_tmul {A' : SheafOfModules.{u} (structureRingSheaf Z)} (u : A ⟶ A')
    (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    (u ▷ B).val.app U (tmul Z A B U a b) = tmul Z A' B U (u.val.app U a) b :=
  DCAG.TensorSheafWorld.whiskerRight_val_app_tensorSheafUnit Z.sheaf
    (structureSheafRing Z).property U u B a b

/-- `A ⊗ v` sends `a ⊗ b` to `a ⊗ v(b)`. -/
theorem whiskerLeft_tmul {B' : SheafOfModules.{u} (structureRingSheaf Z)} (v : B ⟶ B')
    (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    (A ◁ v).val.app U (tmul Z A B U a b) = tmul Z A B' U a (v.val.app U b) :=
  DCAG.TensorSheafWorld.whiskerLeft_val_app_tensorSheafUnit Z.sheaf
    (structureSheafRing Z).property U A v a b

/-- `u ⊗ v` sends `a ⊗ b` to `u(a) ⊗ v(b)`. -/
theorem tensorHom_tmul {A' B' : SheafOfModules.{u} (structureRingSheaf Z)} (u : A ⟶ A')
    (v : B ⟶ B') (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    (u ⊗ₘ v).val.app U (tmul Z A B U a b) =
      tmul Z A' B' U (u.val.app U a) (v.val.app U b) := by
  rw [MonoidalCategory.tensorHom_def, SheafOfModules.comp_val_app_apply, whiskerRight_tmul,
    whiskerLeft_tmul]

/-- The associator sends `(a ⊗ b) ⊗ d` to `a ⊗ (b ⊗ d)`. -/
theorem associator_hom_tmul (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U)
    (d : D.val.obj U) :
    (α_ A B D).hom.val.app U (tmul Z (A ⊗ B) D U (tmul Z A B U a b) d) =
      tmul Z A (B ⊗ D) U a (tmul Z B D U b d) :=
  DCAG.TensorSheafWorld.associator_hom_val_app_tensorSheafUnit Z.sheaf
    (structureSheafRing Z).property A B D U a b d

/-- The left unitor sends `r ⊗ b` to `r • b`. -/
theorem leftUnitor_hom_tmul (U : (Opens Z.carrier)ᵒᵖ)
    (r : (structureRingSheaf Z).obj.obj U) (b : B.val.obj U) :
    (λ_ B).hom.val.app U
        (tmul Z (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z))) B U r b) = r • b :=
  DCAG.TensorSheafWorld.leftUnitor_hom_val_app_tensorSheafUnit Z.sheaf
    (structureSheafRing Z).property B U r b

/-- The right unitor sends `a ⊗ r` to `r • a`. -/
theorem rightUnitor_hom_tmul (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U)
    (r : (structureRingSheaf Z).obj.obj U) :
    (ρ_ A).hom.val.app U
        (tmul Z A (𝟙_ (SheafOfModules.{u} (structureRingSheaf Z))) U a r) = r • a :=
  DCAG.TensorSheafWorld.rightUnitor_hom_val_app_tensorSheafUnit Z.sheaf
    (structureSheafRing Z).property A U a r

/-- The section `1` of the unit object. -/
noncomputable def oneSec (W : RingedSpace.{u, u}) (U : (Opens W.carrier)ᵒᵖ) :
    (𝟙_ (SheafOfModules.{u} (structureRingSheaf W))).val.obj U :=
  (1 : (structureRingSheaf W).obj.obj U)

/-- The unit of a sheaf of graded algebras, as a morphism from the unit object. -/
noncomputable def oneMorphism (G : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z)) :
    𝟙_ (SheafOfModules.{u} (structureRingSheaf Z)) ⟶ G.piece 0 :=
  SheafOfModules.GradedAlgebra.oneHom G

/-- `oneMorphism G` sends `1` to the unit of `G`. -/
theorem oneMorphism_val_app_oneSec
    (G : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z))
    (U : (Opens Z.carrier)ᵒᵖ) :
    (oneMorphism G).val.app U (oneSec Z U) = G.one.eval U :=
  (SheafOfModules.GradedAlgebra.oneHom_val_app G U 1).trans (one_smul _ _)

/-- The section of a morphism `h` from the unit object is `h(1)`. -/
theorem unitHomEquiv_eval (M : SheafOfModules.{u} (structureRingSheaf Z))
    (h : 𝟙_ (SheafOfModules.{u} (structureRingSheaf Z)) ⟶ M) (U : (Opens Z.carrier)ᵒᵖ) :
    (M.unitHomEquiv h).eval U = h.val.app U (oneSec Z U) :=
  rfl

/-- The multiplication of a sheaf of graded algebras, as a morphism from the tensor product. -/
noncomputable def mulHom (G : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z))
    (i j : ℤ) : G.piece i ⊗ G.piece j ⟶ G.piece (i + j) :=
  SheafOfModules.GradedAlgebra.mulSheaf G i j

/-- `mulHom G i j` sends `x ⊗ y` to `xy`. -/
theorem mulHom_tmul (G : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z)) (i j : ℤ)
    (U : (Opens Z.carrier)ᵒᵖ) (x : (G.piece i).val.obj U) (y : (G.piece j).val.obj U) :
    (mulHom G i j).val.app U (tmul Z (G.piece i) (G.piece j) U x y) = (G.mul i j).app U x y :=
  SheafOfModules.GradedAlgebra.mulSheaf_unit G i j U x y

/-- The multiplication is associative. -/
theorem mulHom_assoc (G : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z))
    (i j k : ℤ) :
    mulHom G i j ▷ G.piece k ≫ mulHom G (i + j) k =
      (α_ (G.piece i) (G.piece j) (G.piece k)).hom ≫ G.piece i ◁ mulHom G j k ≫
        (mulHom G i (j + k) ≫ eqToHom (congrArg G.piece (add_assoc i j k).symm)) :=
  DCAG.TensorSheafWorld.mulSheaf_assoc Z.sheaf
    (structureSheafRing Z).property G i j k

/-- The unit is a left unit of the multiplication. -/
theorem oneMorphism_mulHom (G : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z))
    (i : ℤ) :
    oneMorphism G ▷ G.piece i ≫ mulHom G 0 i =
      (λ_ (G.piece i)).hom ≫ eqToHom (congrArg G.piece (zero_add i).symm) :=
  SheafOfModules.GradedAlgebra.mulSheaf_one_mul G
    (structureSheafRing Z).property i

/-- The unit is a right unit of the multiplication. -/
theorem mulHom_oneMorphism (G : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Z))
    (i : ℤ) :
    G.piece i ◁ oneMorphism G ≫ mulHom G i 0 =
      (ρ_ (G.piece i)).hom ≫ eqToHom (congrArg G.piece (add_zero i).symm) :=
  SheafOfModules.GradedAlgebra.mulSheaf_mul_one G
    (structureSheafRing Z).property i

end Sections

/-! ### Extensionality for morphisms out of a pullback -/

section Pullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Two morphisms from `f^* M` that agree on the pullbacks of sections of `M` are equal. -/
theorem pullback_hom_ext {M : SheafOfModules.{u} (structureRingSheaf Y)}
    {N : SheafOfModules.{u} (structureRingSheaf X)}
    {θ₁ θ₂ : (pullbackFunctor f).obj M ⟶ N}
    (h : ∀ (U : (Opens Y.carrier)ᵒᵖ) (x : M.val.obj U),
      θ₁.val.app ((opensMap f).op.obj U) (pullbackUnit f M U x) =
        θ₂.val.app ((opensMap f).op.obj U) (pullbackUnit f M U x)) :
    θ₁ = θ₂ := by
  refine ((pullbackAdjunction f).homEquiv M N).injective ?_
  ext U x
  exact (SheafOfModules.GradedAlgebra.homEquiv_val_app f θ₁ U x).trans ((h U x).trans
    (SheafOfModules.GradedAlgebra.homEquiv_val_app f θ₂ U x).symm)

/-- Two morphisms from `f^*(A ⊗ B)` that agree on the pullbacks of the `a ⊗ b` are equal. -/
theorem pullback_tensor_hom_ext {A B : SheafOfModules.{u} (structureRingSheaf Y)}
    {N : SheafOfModules.{u} (structureRingSheaf X)}
    {θ₁ θ₂ : (pullbackFunctor f).obj (A ⊗ B) ⟶ N}
    (h : ∀ (U : (Opens Y.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U),
      θ₁.val.app ((opensMap f).op.obj U) (pullbackUnit f (A ⊗ B) U (tmul Y A B U a b)) =
        θ₂.val.app ((opensMap f).op.obj U) (pullbackUnit f (A ⊗ B) U (tmul Y A B U a b))) :
    θ₁ = θ₂ := by
  refine ((pullbackAdjunction f).homEquiv (A ⊗ B) N).injective ?_
  refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := Y.sheaf) (F := A) (G := B)
    (Q := (pushforwardFunctor f).obj N) fun U a b ↦ ?_
  exact (SheafOfModules.GradedAlgebra.homEquiv_val_app f θ₁ U _).trans
    ((h U a b).trans (SheafOfModules.GradedAlgebra.homEquiv_val_app f θ₂ U _).symm)

/-- Two morphisms from `f^*((A ⊗ B) ⊗ D)` that agree on the pullbacks of the `(a ⊗ b) ⊗ d` are
equal. -/
theorem pullback_tensor_hom_ext₂ {A B D : SheafOfModules.{u} (structureRingSheaf Y)}
    {N : SheafOfModules.{u} (structureRingSheaf X)}
    {θ₁ θ₂ : (pullbackFunctor f).obj ((A ⊗ B) ⊗ D) ⟶ N}
    (h : ∀ (U : (Opens Y.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) (d : D.val.obj U),
      θ₁.val.app ((opensMap f).op.obj U)
          (pullbackUnit f ((A ⊗ B) ⊗ D) U (tmul Y (A ⊗ B) D U (tmul Y A B U a b) d)) =
        θ₂.val.app ((opensMap f).op.obj U)
          (pullbackUnit f ((A ⊗ B) ⊗ D) U (tmul Y (A ⊗ B) D U (tmul Y A B U a b) d))) :
    θ₁ = θ₂ := by
  refine ((pullbackAdjunction f).homEquiv ((A ⊗ B) ⊗ D) N).injective ?_
  refine PresheafOfModules.tensorSheaf_hom_ext₂ (Osharp := Y.sheaf) (F := A) (G := B) (H := D)
    (Q := (pushforwardFunctor f).obj N) fun U a b d ↦ ?_
  exact (SheafOfModules.GradedAlgebra.homEquiv_val_app f θ₁ U _).trans
    ((h U a b d).trans (SheafOfModules.GradedAlgebra.homEquiv_val_app f θ₂ U _).symm)

variable (A B D : SheafOfModules.{u} (structureRingSheaf Y))

/-- The morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B`. -/
noncomputable def pullbackTensorComparison :
    (pullbackFunctor f).obj (A ⊗ B) ⟶
      (pullbackFunctor f).obj A ⊗ (pullbackFunctor f).obj B :=
  comparison f A B

/-- The comparison `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B` is an isomorphism. -/
instance isIso_pullbackTensorComparison : IsIso (pullbackTensorComparison f A B) :=
  DCAG.PullbackTensor.isIso_comparison f A B

/-- `pullbackTensorComparison` sends the pullback of `a ⊗ b` to the tensor product of the pullbacks.
-/
theorem pullbackTensorComparison_pullbackUnit (U : (Opens Y.carrier)ᵒᵖ) (a : A.val.obj U)
    (b : B.val.obj U) :
    (pullbackTensorComparison f A B).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A ⊗ B) U (tmul Y A B U a b)) =
      tmul X ((pullbackFunctor f).obj A) ((pullbackFunctor f).obj B) ((opensMap f).op.obj U)
        (pullbackUnit f A U a) (pullbackUnit f B U b) :=
  DCAG.RingedSpace.comparison_pullbackUnit_unit_tmul f A B U a b

/-- The morphism `f^* O_Y ⟶ O_X`. -/
noncomputable def pullbackUnitComparison :
    (pullbackFunctor f).obj (𝟙_ (SheafOfModules.{u} (structureRingSheaf Y))) ⟶
      𝟙_ (SheafOfModules.{u} (structureRingSheaf X)) :=
  DCAG.PullbackAlgebra.unitComparison f

/-- The comparison `f^*𝒪_Y ⟶ 𝒪_X` is an isomorphism. -/
instance isIso_pullbackUnitComparison : IsIso (pullbackUnitComparison f) :=
  DCAG.PullbackAlgebra.isIso_unitComparison f

/-- The comparison of the structure sheaves sends the pullback of a local section `r` of `𝒪_Y` to
`f^♯(r)`. -/
theorem pullbackUnitComparison_pullbackUnit (U : (Opens Y.carrier)ᵒᵖ)
    (r : (structureRingSheaf Y).obj.obj U) :
    (pullbackUnitComparison f).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (𝟙_ (SheafOfModules.{u} (structureRingSheaf Y))) U r) = sharp f U r :=
  DCAG.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit f U r

/-- The structure morphism of `f` preserves the unit section. -/
theorem sharp_one (U : (Opens Y.carrier)ᵒᵖ) :
    sharp f U 1 = (1 : (structureRingSheaf X).obj.obj ((opensMap f).op.obj U)) :=
  map_one _

/-- The comparison of the structure sheaves sends the pullback of `1` to `1`. -/
theorem pullbackUnitComparison_oneSec (U : (Opens Y.carrier)ᵒᵖ) :
    (pullbackUnitComparison f).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (𝟙_ (SheafOfModules.{u} (structureRingSheaf Y))) U (oneSec Y U)) =
      oneSec X ((opensMap f).op.obj U) :=
  (pullbackUnitComparison_pullbackUnit f U 1).trans (sharp_one f U)

/-! ### Naturality in each variable -/

variable {A B D}

/-- `pullbackTensorComparison` is natural in the first variable. -/
theorem pullbackTensorComparison_naturality_left
    {A' : SheafOfModules.{u} (structureRingSheaf Y)} (u : A ⟶ A') :
    (pullbackFunctor f).map (u ▷ B) ≫ pullbackTensorComparison f A' B =
      pullbackTensorComparison f A B ≫ ((pullbackFunctor f).map u ▷ (pullbackFunctor f).obj B) :=
  pullback_tensor_hom_ext f fun U a b ↦ by
    rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      pullbackUnit_naturality, whiskerRight_tmul, pullbackTensorComparison_pullbackUnit,
      pullbackTensorComparison_pullbackUnit, whiskerRight_tmul, pullbackUnit_naturality]

/-- `pullbackTensorComparison` is natural in the second variable. -/
theorem pullbackTensorComparison_naturality_right
    {B' : SheafOfModules.{u} (structureRingSheaf Y)} (v : B ⟶ B') :
    (pullbackFunctor f).map (A ◁ v) ≫ pullbackTensorComparison f A B' =
      pullbackTensorComparison f A B ≫ ((pullbackFunctor f).obj A ◁ (pullbackFunctor f).map v) :=
  pullback_tensor_hom_ext f fun U a b ↦ by
    rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      pullbackUnit_naturality, whiskerLeft_tmul, pullbackTensorComparison_pullbackUnit,
      pullbackTensorComparison_pullbackUnit, whiskerLeft_tmul, pullbackUnit_naturality]

/-! ### Compatibility with the associator and the unitors -/

variable (A B D)

/-- `pullbackTensorComparison` respects the associators. -/
theorem pullbackTensorComparison_associator :
    (pullbackFunctor f).map (α_ A B D).hom ≫ pullbackTensorComparison f A (B ⊗ D) ≫
        ((pullbackFunctor f).obj A ◁ pullbackTensorComparison f B D) =
      pullbackTensorComparison f (A ⊗ B) D ≫
        (pullbackTensorComparison f A B ▷ (pullbackFunctor f).obj D) ≫
          (α_ ((pullbackFunctor f).obj A) ((pullbackFunctor f).obj B)
            ((pullbackFunctor f).obj D)).hom :=
  pullback_tensor_hom_ext₂ f fun U a b d ↦ by
    rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      pullbackUnit_naturality, associator_hom_tmul, pullbackTensorComparison_pullbackUnit,
      whiskerLeft_tmul, pullbackTensorComparison_pullbackUnit,
      pullbackTensorComparison_pullbackUnit, whiskerRight_tmul,
      pullbackTensorComparison_pullbackUnit, associator_hom_tmul]

/-- `pullbackTensorComparison` respects the left unitors. -/
theorem pullbackTensorComparison_leftUnitor :
    (pullbackFunctor f).map (λ_ A).hom =
      pullbackTensorComparison f (𝟙_ (SheafOfModules.{u} (structureRingSheaf Y))) A ≫
        (pullbackUnitComparison f ▷ (pullbackFunctor f).obj A) ≫
          (λ_ ((pullbackFunctor f).obj A)).hom :=
  pullback_tensor_hom_ext f fun U r a ↦ by
    rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      pullbackUnit_naturality]
    refine ((congrArg (pullbackUnit f A U) (leftUnitor_hom_tmul U r a)).trans
      (pullbackUnit_smul f A U r a)).trans ?_
    rw [pullbackTensorComparison_pullbackUnit, whiskerRight_tmul,
      pullbackUnitComparison_pullbackUnit f U r]
    exact (leftUnitor_hom_tmul _ _ _).symm

/-- `pullbackTensorComparison` respects the right unitors. -/
theorem pullbackTensorComparison_rightUnitor :
    (pullbackFunctor f).map (ρ_ A).hom =
      pullbackTensorComparison f A (𝟙_ (SheafOfModules.{u} (structureRingSheaf Y))) ≫
        ((pullbackFunctor f).obj A ◁ pullbackUnitComparison f) ≫
          (ρ_ ((pullbackFunctor f).obj A)).hom :=
  pullback_tensor_hom_ext f fun U a r ↦ by
    rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      pullbackUnit_naturality]
    refine ((congrArg (pullbackUnit f A U) (rightUnitor_hom_tmul U a r)).trans
      (pullbackUnit_smul f A U r a)).trans ?_
    rw [pullbackTensorComparison_pullbackUnit, whiskerLeft_tmul,
      pullbackUnitComparison_pullbackUnit f U r]
    exact (rightUnitor_hom_tmul _ _ _).symm

/-- The data of a monoidal functor on `f^*`. -/
@[ega "0 4.3.4" "εIso"]
noncomputable def pullbackCoreMonoidal : (pullbackFunctor f).CoreMonoidal :=
  Functor.CoreMonoidal.mk'
    (εIso := (asIso (pullbackUnitComparison f)).symm)
    (μIso := fun M N ↦ (asIso (pullbackTensorComparison f M N)).symm)
    (μIso_inv_natural_left := fun u N ↦
      (pullbackTensorComparison_naturality_left f (B := N) u).symm)
    (μIso_inv_natural_right := fun M v ↦
      (pullbackTensorComparison_naturality_right f (A := M) v).symm)
    (oplax_associativity := fun M N P ↦ (pullbackTensorComparison_associator f M N P).symm)
    (oplax_left_unitality := fun M ↦ by
      rw [← cancel_mono (λ_ ((pullbackFunctor f).obj M)).hom, Iso.inv_hom_id, Category.assoc,
        Category.assoc]
      simp only [Iso.symm_inv, asIso_hom]
      rw [← pullbackTensorComparison_leftUnitor, ← CategoryTheory.Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id])
    (oplax_right_unitality := fun M ↦ by
      rw [← cancel_mono (ρ_ ((pullbackFunctor f).obj M)).hom, Iso.inv_hom_id, Category.assoc,
        Category.assoc]
      simp only [Iso.symm_inv, asIso_hom]
      rw [← pullbackTensorComparison_rightUnitor, ← CategoryTheory.Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id])

/-- The functor `f^*` is monoidal. -/
@[instance_reducible]
noncomputable def pullbackComparisonMonoidal : (pullbackFunctor f).Monoidal :=
  (pullbackCoreMonoidal f).toMonoidal

end Pullback

end DCAG.PullbackTensorCoherence

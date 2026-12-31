/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AlgebraTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChangeFunctor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadruplePullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.SituationRestrict
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionPullback

/-!
# Transport of quadruples along an isomorphism of graded algebras

Let `Φ : 𝒜 ⟶ ℬ` be a homomorphism of graded algebras on a scheme `X` that preserves the unit. For a
morphism `f : T ⟶ X` a quadruple `(d, f, L, ψ)` for `ℬ` gives one for `𝒜`, by composing `ψ` with the
inverse image of `Φ`, if every component of `Φ` is an isomorphism. This is a bijection of quadruples
and of classes for strict equivalence, natural in `T`. For an open immersion `X ⟶ S` it applies to
the comparison of the restriction of a graded algebra on `S` with its inverse image.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.unitalHomInverse`: the inverse of a homomorphism
  whose components are isomorphisms.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.algebraTransport`: the map `ψ` for `𝒜`
  given by one for `ℬ`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.algebraTransport`: the quadruple for `𝒜`
  given by one for `ℬ`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.algebraTransportEquiv`: the bijection of the sets
  `F_d(T)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.restrictPullbackEquiv`: the bijection for the
  restriction and the inverse image of a graded algebra on an open subscheme.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_algebraTransport_iff`:
  the transport respects strict equivalence.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.algebraTransport_pullback`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.algebraTransport_pullback`: the transport is
  natural in the test scheme.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower
open DCAG.AlgebraicGeometry.RelativeProjBridge

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T T' X S : Scheme.{u}}

/-! ### Generalities about homomorphisms of sheaves of graded algebras -/

section Generalities

variable {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}

/-- A homomorphism of graded algebras commutes with the identification of the pieces of equal
degrees. -/
theorem unitalHom_app_eqToHom (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) {p q : ℤ}
    (h : p = q) :
    Φ.app p ≫ eqToHom (congrArg B.piece h) = eqToHom (congrArg A.piece h) ≫ Φ.app q := by
  subst h
  simp

/-- A homomorphism of graded algebras that preserves the unit commutes with the multiplications, as
morphisms from tensor products. -/
theorem unitalHom_mulSheaf_comp (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (i j : ℤ) :
    A.mulSheaf i j ≫ Φ.app (i + j) = (Φ.app i ⊗ₘ Φ.app j) ≫ B.mulSheaf i j :=
  mulSheaf_comp_app A B Φ.toHom i j

/-- A homomorphism of graded algebras that preserves the unit carries the unit to the unit, as
morphisms from the unit object. -/
theorem oneHom_comp_app_zero (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) :
    SheafOfModules.GradedAlgebra.oneHom A ≫ Φ.app 0 =
      SheafOfModules.GradedAlgebra.oneHom B :=
  (SheafOfModules.unitHomEquiv_symm_comp A.one (Φ.app 0)).trans
    (congrArg (B.piece 0).unitHomEquiv.symm Φ.sectionsMap_one)

/-- If `a ≫ b` is the identity of a sheaf of modules, then `b (a z) = z` for every local section
`z`. -/
theorem val_app_roundtrip
    {M N : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)} (a : M ⟶ N) (b : N ⟶ M)
    (hab : a ≫ b = 𝟙 M)
    (U : (TopologicalSpace.Opens X.toRingedSpace.carrier)ᵒᵖ) (z : M.val.obj U) :
    b.val.app U (a.val.app U z) = z :=
  (SheafOfModules.comp_val_app_apply a b U z).symm.trans
    (congrArg (fun f : M ⟶ M ↦ f.val.app U z) hab)

/-- The inverse of a homomorphism of graded algebras that preserves the unit and whose components
are isomorphisms. -/
def unitalHomInverse (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (h : ∀ n : ℤ, IsIso (Φ.app n)) : SheafOfModules.GradedAlgebra.UnitalHom B A where
  app n := @inv _ _ _ _ (Φ.app n) (h n)
  map_mul i j U x y := by
    have hfwd : ∀ (n : ℤ) (z : (B.piece n).val.obj U),
        (Φ.app n).val.app U ((@inv _ _ _ _ (Φ.app n) (h n)).val.app U z) = z := fun n z ↦
      val_app_roundtrip (@inv _ _ _ _ (Φ.app n) (h n)) (Φ.app n)
        (@IsIso.inv_hom_id _ _ _ _ (Φ.app n) (h n)) U z
    have key := Φ.map_mul i j U ((@inv _ _ _ _ (Φ.app i) (h i)).val.app U x)
      ((@inv _ _ _ _ (Φ.app j) (h j)).val.app U y)
    rw [hfwd i x, hfwd j y] at key
    rw [← key, val_app_roundtrip (Φ.app (i + j)) (@inv _ _ _ _ (Φ.app (i + j)) (h (i + j)))
      (@IsIso.hom_inv_id _ _ _ _ (Φ.app (i + j)) (h (i + j)))]
  map_one U := by
    rw [← Φ.map_one U, val_app_roundtrip (Φ.app 0) (@inv _ _ _ _ (Φ.app 0) (h 0))
      (@IsIso.hom_inv_id _ _ _ _ (Φ.app 0) (h 0))]

/-- The components of the inverse are the inverses of the components. -/
@[simp] theorem unitalHomInverse_app (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (h : ∀ n : ℤ, IsIso (Φ.app n)) (n : ℤ) :
    (unitalHomInverse Φ h).app n = @inv _ _ _ _ (Φ.app n) (h n) := rfl

/-- The components of the inverse are isomorphisms. -/
theorem isIso_unitalHomInverse_app (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (h : ∀ n : ℤ, IsIso (Φ.app n)) (n : ℤ) : IsIso ((unitalHomInverse Φ h).app n) :=
  @IsIso.inv_isIso _ _ _ _ (Φ.app n) (h n)

end Generalities

/-! ### The map `ψ` of a quadruple, transported along a unital homomorphism -/

namespace Twisting

variable {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}

/-- The inverse image of `Φ` carries the unit of `f^*𝒜` to the unit of `f^*ℬ`. -/
theorem pullbackOne_comp_map_app_zero (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (f : T ⟶ X) :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map (Φ.app 0) =
      DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) B := by
  rw [DCAG.PullbackStrictUnit.pullbackOne_eq, DCAG.PullbackStrictUnit.pullbackOne_eq,
    Category.assoc, ← CategoryTheory.Functor.map_comp, oneHom_comp_app_zero Φ]

/-- The inverse image of `Φ` respects the multiplications of `f^*𝒜^{(d)}` and `f^*ℬ^{(d)}`. -/
theorem algebraTransport_key (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (f : T ⟶ X)
    (d i j : ℤ) :
    pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d)) ≫
        ((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ⊗ₘ
            (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (j * d))) ≫
          inv (pullbackTensorComparison (ringedSpaceHom f) (B.piece (i * d))
              (B.piece (j * d))) ≫
            (pullbackFunctor (ringedSpaceHom f)).map
              (B.mulSheaf (i * d) (j * d) ≫
                eqToHom (congrArg B.piece (by ring : i * d + j * d = (i + j) * d))) =
      (pullbackFunctor (ringedSpaceHom f)).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map (Φ.app ((i + j) * d)) := by
  have halg : (Φ.app (i * d) ⊗ₘ Φ.app (j * d)) ≫ B.mulSheaf (i * d) (j * d) ≫
        eqToHom (congrArg B.piece (by ring : i * d + j * d = (i + j) * d)) =
      (A.mulSheaf (i * d) (j * d) ≫
          eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        Φ.app ((i + j) * d) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg
            (fun z ↦ z ≫ eqToHom (congrArg B.piece
              (by ring : i * d + j * d = (i + j) * d)))
            (unitalHom_mulSheaf_comp Φ (i * d) (j * d)).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun z ↦ A.mulSheaf (i * d) (j * d) ≫ z)
              (unitalHom_app_eqToHom Φ
                (show i * d + j * d = (i + j) * d by ring))).trans
            (Category.assoc _ _ _).symm)))
  rw [← Category.assoc, ← pullbackTensorComparison_naturality_tensorHom (ringedSpaceHom f)
      (Φ.app (i * d)) (Φ.app (j * d)), Category.assoc, IsIso.hom_inv_id_assoc,
    ← CategoryTheory.Functor.map_comp]
  exact (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom f)).map z) halg).trans
    ((pullbackFunctor (ringedSpaceHom f)).map_comp
      (A.mulSheaf (i * d) (j * d) ≫
        eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d)))
      (Φ.app ((i + j) * d)))

variable {d : ℤ} {f : T ⟶ X} {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- If a family of maps from the pieces of `f^*ℬ^{(d)}` to the tensor powers of `L` is
multiplicative in the bidegree `(i, j)`, then so is its composite with the inverse image of `Φ`. -/
theorem algebraTransport_app_mul (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (b : ∀ n : ℤ, (pullbackFunctor (ringedSpaceHom f)).obj (B.piece (n * d)) ⟶
      (laurent L).piece n) (i j : ℤ)
    (hb : (b i ⊗ₘ b j) ≫ (laurent L).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (B.piece (i * d)) (B.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
            (B.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg B.piece (by ring : i * d + j * d = (i + j) * d))) ≫
          b (i + j)) :
    (((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ≫ b i) ⊗ₘ
          ((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (j * d)) ≫ b j)) ≫
        (laurent L).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
            (A.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
          (pullbackFunctor (ringedSpaceHom f)).map (Φ.app ((i + j) * d)) ≫ b (i + j) := by
  have hRHS : ((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ⊗ₘ
          (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (j * d))) ≫
        inv (pullbackTensorComparison (ringedSpaceHom f) (B.piece (i * d))
            (B.piece (j * d))) ≫
          (pullbackFunctor (ringedSpaceHom f)).map
            (B.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg B.piece (by ring : i * d + j * d = (i + j) * d))) =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
            (A.mulSheaf (i * d) (j * d) ≫
              eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
          (pullbackFunctor (ringedSpaceHom f)).map (Φ.app ((i + j) * d)) := by
    rw [IsIso.eq_inv_comp]
    exact algebraTransport_key Φ f d i j
  refine Eq.trans (congrArg (fun z ↦ z ≫ (laurent L).mulSheaf i j)
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg
    (fun z ↦ ((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ⊗ₘ
      (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (j * d))) ≫ z) hb) ?_
  exact (reassoc_of% hRHS) (b (i + j))

/-- If such a family preserves the unit, then so does its composite with the inverse image of
`Φ`. -/
theorem algebraTransport_app_one (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (b : ∀ n : ℤ, (pullbackFunctor (ringedSpaceHom f)).obj (B.piece (n * d)) ⟶
      (laurent L).piece n)
    (hb : DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) B ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg B.piece (by ring : (0 : ℤ) = 0 * d))) ≫ b 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent L)) :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
            (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
          (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (0 * d)) ≫ b 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent L) := by
  have hpre : (DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d)))) ≫
      (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (0 * d)) =
      DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) B ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg B.piece (by ring : (0 : ℤ) = 0 * d))) := by
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← unitalHom_app_eqToHom Φ (show (0 : ℤ) = 0 * d by ring),
      CategoryTheory.Functor.map_comp, ← Category.assoc,
      pullbackOne_comp_map_app_zero Φ f]
  rwa [← Category.assoc, ← Category.assoc, hpre, Category.assoc]

/-- The map `ψ` for `𝒜` given by a map `ψ` for `ℬ`. In degree `i` it is the inverse image of `Φ` in
degree `i d` followed by the given component. -/
def algebraTransport (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (χ : Twisting f B d L) :
    Twisting f A d L where
  app i := (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ≫ χ.app i
  app_mul i j := algebraTransport_app_mul Φ χ.app i j (χ.app_mul i j)
  app_one := algebraTransport_app_one Φ χ.app χ.app_one

/-- The components of the transported map. -/
@[simp] theorem algebraTransport_app (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (χ : Twisting f B d L) (i : ℤ) :
    (algebraTransport Φ χ).app i =
      (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ≫ χ.app i := rfl

/-- The transport commutes with the pullback along a morphism of test schemes, on the components. -/
theorem algebraTransport_pullbackApp_eq (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (χ : Twisting f B d L) (g : T' ⟶ T) (i : ℤ) :
    compComparison g f (A.piece (i * d)) ≫
        (pullbackFunctor (ringedSpaceHom g)).map
            ((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ≫ χ.app i) ≫
          laurentPullback g L i =
      (pullbackFunctor (ringedSpaceHom (g ≫ f))).map (Φ.app (i * d)) ≫
        compComparison g f (B.piece (i * d)) ≫
          (pullbackFunctor (ringedSpaceHom g)).map (χ.app i) ≫ laurentPullback g L i := by
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc,
    compComparison_naturality g f (Φ.app (i * d)), Category.assoc, Category.assoc]

end Twisting

/-! ### Quadruples, transported -/

namespace Quadruple

variable {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}
  {d : ℤ} {f : T ⟶ X}

/-- The quadruple for `𝒜` given by a quadruple for `ℬ`, if every component of `Φ : 𝒜 ⟶ ℬ` is an
isomorphism. The invertible module does not change. -/
def algebraTransport (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (h : ∀ n : ℤ, IsIso (Φ.app n)) (P : Quadruple f B d) : Quadruple f A d where
  L := P.L
  isInvertible := P.isInvertible
  twisting := Twisting.algebraTransport Φ P.twisting
  epi_app_one := by
    have := h (1 * d)
    have := P.epi_app_one
    exact epi_comp _ _

/-- The transport does not change the invertible module. -/
@[simp] theorem algebraTransport_L (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (h : ∀ n : ℤ, IsIso (Φ.app n)) (P : Quadruple f B d) :
    (algebraTransport Φ h P).L = P.L := rfl

/-- The components of the map `ψ` of the transported quadruple. -/
@[simp] theorem algebraTransport_twisting_app (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (h : ∀ n : ℤ, IsIso (Φ.app n)) (P : Quadruple f B d) (i : ℤ) :
    (algebraTransport Φ h P).twisting.app i =
      (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (i * d)) ≫ P.twisting.app i := rfl

/-- The transport along `Φ` followed by the transport along `Ψ` is the identity if `Ψ ≫ Φ` is the
identity in every degree. -/
private theorem algebraTransport_algebraTransport_of_comp_eq_id
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (h : ∀ n : ℤ, IsIso (Φ.app n))
    (Ψ : SheafOfModules.GradedAlgebra.UnitalHom B A) (h' : ∀ n : ℤ, IsIso (Ψ.app n))
    (hΨΦ : ∀ n, Ψ.app n ≫ Φ.app n = 𝟙 _) (P : Quadruple f B d) :
    algebraTransport Ψ h' (algebraTransport Φ h P) = P :=
  Quadruple.ext rfl fun i ↦ heq_of_eq (by
    simp [← Functor.map_comp_assoc, hΨΦ])

/-- The transports along `Φ` and along its inverse are inverse to one another, first identity. -/
theorem algebraTransport_inverse_algebraTransport
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (h : ∀ n : ℤ, IsIso (Φ.app n))
    (P : Quadruple f B d) :
    algebraTransport (unitalHomInverse Φ h) (isIso_unitalHomInverse_app Φ h)
        (algebraTransport Φ h P) = P :=
  algebraTransport_algebraTransport_of_comp_eq_id Φ h _ (isIso_unitalHomInverse_app Φ h)
    (fun n ↦ @IsIso.inv_hom_id _ _ _ _ (Φ.app n) (h n)) P

/-- The transports along `Φ` and along its inverse are inverse to one another, second identity. -/
theorem algebraTransport_algebraTransport_inverse
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (h : ∀ n : ℤ, IsIso (Φ.app n))
    (P : Quadruple f A d) :
    algebraTransport Φ h
        (algebraTransport (unitalHomInverse Φ h) (isIso_unitalHomInverse_app Φ h) P) = P :=
  algebraTransport_algebraTransport_of_comp_eq_id _ (isIso_unitalHomInverse_app Φ h) Φ h
    (fun n ↦ @IsIso.hom_inv_id _ _ _ _ (Φ.app n) (h n)) P

/-- Two quadruples are strictly equivalent if and only if their transports are. -/
theorem strictlyEquivalent_algebraTransport_iff (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (h : ∀ n : ℤ, IsIso (Φ.app n)) {P Q : Quadruple f B d} :
    StrictlyEquivalent (algebraTransport Φ h P) (algebraTransport Φ h Q) ↔
      StrictlyEquivalent P Q := by
  rw [strictlyEquivalent_iff_exists_hom, strictlyEquivalent_iff_exists_hom]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n ↦ ?_⟩
    let : IsIso (Φ.app (n * d)) := h (n * d)
    refine (cancel_epi ((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (n * d)))).mp ?_
    exact (Category.assoc _ _ _).symm.trans (hc n)
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n ↦ ?_⟩
    exact (Category.assoc _ _ _).trans
      (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom f)).map (Φ.app (n * d)) ≫ z) (hc n))

/-- The transport of quadruples commutes with the pullback along a morphism of test schemes. -/
theorem algebraTransport_pullback (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (h : ∀ n : ℤ, IsIso (Φ.app n)) (P : Quadruple f B d) (g : T' ⟶ T) :
    (algebraTransport Φ h P).pullback g = algebraTransport Φ h (P.pullback g) :=
  Quadruple.ext rfl fun i ↦ heq_of_eq
    (Twisting.algebraTransport_pullbackApp_eq Φ P.twisting g i)

end Quadruple

/-! ### The sets `F_d(T)`, transported -/

namespace Fd

variable {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (h : ∀ n : ℤ, IsIso (Φ.app n)) (d : ℤ)

/-- The map from `F_d(T)` for `ℬ` to `F_d(T)` for `𝒜`. It sends the class of a quadruple to the
class of its transport. -/
def algebraTransport {T : Scheme.{u}} (ξ : Fd B d T) : Fd A d T :=
  ⟨ξ.1,
    Quotient.map (fun P : Quadruple ξ.1 B d ↦ Quadruple.algebraTransport Φ h P)
      (fun _ _ hPQ ↦ (Quadruple.strictlyEquivalent_algebraTransport_iff Φ h).mpr hPQ) ξ.2⟩

/-- The transport does not change the morphism to `X`. -/
@[simp] theorem algebraTransport_fst {T : Scheme.{u}} (ξ : Fd B d T) :
    (algebraTransport Φ h d ξ).1 = ξ.1 := rfl

/-- The transport of the class of a quadruple is the class of its transport. -/
@[simp] theorem algebraTransport_mk {T : Scheme.{u}} (f : T ⟶ X) (P : Quadruple f B d) :
    algebraTransport Φ h d (Fd.mk f P) = Fd.mk f (Quadruple.algebraTransport Φ h P) := rfl

/-- The bijection of the sets `F_d(T)` for `ℬ` and for `𝒜` given by a homomorphism `Φ : 𝒜 ⟶ ℬ` whose
components are isomorphisms. -/
def algebraTransportEquiv (T : Scheme.{u}) : Fd B d T ≃ Fd A d T where
  toFun ξ := algebraTransport Φ h d ξ
  invFun ξ :=
    algebraTransport (unitalHomInverse Φ h) (isIso_unitalHomInverse_app Φ h) d ξ
  left_inv ξ := by
    obtain ⟨f, q⟩ := ξ
    induction q using Quotient.ind with
    | _ P =>
      exact congrArg (Fd.mk f)
        (Quadruple.algebraTransport_inverse_algebraTransport Φ h P)
  right_inv ξ := by
    obtain ⟨f, q⟩ := ξ
    induction q using Quotient.ind with
    | _ P =>
      exact congrArg (Fd.mk f)
        (Quadruple.algebraTransport_algebraTransport_inverse Φ h P)

/-- The bijection is the transport. -/
@[simp] theorem algebraTransportEquiv_apply (T : Scheme.{u}) (ξ : Fd B d T) :
    algebraTransportEquiv Φ h d T ξ = algebraTransport Φ h d ξ := rfl

/-- The transport of classes commutes with the pullback along a morphism of test schemes. -/
theorem algebraTransport_pullback {T T' : Scheme.{u}} (g : T' ⟶ T) (ξ : Fd B d T) :
    algebraTransport Φ h d (Fd.pullback g ξ) = Fd.pullback g (algebraTransport Φ h d ξ) := by
  obtain ⟨f, q⟩ := ξ
  induction q using Quotient.ind with
  | _ P => exact (congrArg (Fd.mk (g ≫ f))
      (Quadruple.algebraTransport_pullback Φ h P g)).symm

end Fd

/-! ### The inverse image of a graded algebra under an open immersion -/

section RestrictPullback

variable (A : SheafGradedAlgebra S) (f : X ⟶ S) [IsOpenImmersion f] (d : ℤ)

/-- The components of the comparison of the restriction of a graded algebra with its inverse image
are isomorphisms. -/
theorem isIso_restrictPullbackUnitalHom_app_forall (n : ℤ) :
    IsIso ((restrictPullbackUnitalHom A f).app n) :=
  isIso_restrictPullbackUnitalHom_app A f n

/-- For an open immersion `f : X ⟶ S`, the bijection of the sets `F_d(T)` for the restriction of a
graded algebra to `X` and for its inverse image. -/
def Fd.restrictPullbackEquiv (T : Scheme.{u}) :
    Fd (situationAlgebra (A.restrict f)) d T ≃ Fd (baseAlgebra f (situationAlgebra A)) d T :=
  Fd.algebraTransportEquiv (restrictPullbackUnitalHom A f)
    (isIso_restrictPullbackUnitalHom_app_forall A f) d T

/-- This bijection is natural in the test scheme. -/
theorem Fd.restrictPullbackEquiv_pullback {T T' : Scheme.{u}} (g : T' ⟶ T)
    (ξ : Fd (situationAlgebra (A.restrict f)) d T) :
    Fd.restrictPullbackEquiv A f d T' (Fd.pullback g ξ) =
      Fd.pullback g (Fd.restrictPullbackEquiv A f d T ξ) :=
  Fd.algebraTransport_pullback (restrictPullbackUnitalHom A f)
    (isIso_restrictPullbackUnitalHom_app_forall A f) d g ξ

/-- The inverse of this bijection. -/
def Fd.pullbackRestrictEquiv (T : Scheme.{u}) :
    Fd (baseAlgebra f (situationAlgebra A)) d T ≃ Fd (situationAlgebra (A.restrict f)) d T :=
  (Fd.restrictPullbackEquiv A f d T).symm

end RestrictPullback

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

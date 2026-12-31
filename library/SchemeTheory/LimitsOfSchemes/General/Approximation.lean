/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/General/Approximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.FinitePresentation

/-!
# Affine schemes over an affine base as limits of schemes of finite presentation

A morphism of affine schemes is the limit of a directed inverse system of morphisms of affine
schemes locally of finite presentation over the same target. A quasi-compact open of the base change
of a scheme to the limit comes from a stage.

## Main results

* `AlgebraicGeometry.exists_directedOrder_affine_limit_presentation`: the limit.
* `AlgebraicGeometry.exists_open_baseChange_of_isLimit`: the opens.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.AffineLimitApproximation

attribute [local simp] pullback.lift_fst pullback.lift_snd
  pullback.lift_fst_assoc pullback.lift_snd_assoc

/-- A directed system whose canonical map out of the direct limit is bijective is a directed
colimit. -/
theorem isDirectedColimit_of_bijective
    {R : Type*} [CommRing R] {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {G : ι → Type*} [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
    (f : ∀ ⦃i j⦄, i ≤ j → G i →ₐ[R] G j)
    [DirectedSystem G (fun {_ _} h ↦ ((f h : G _ →ₐ[R] G _) : G _ → G _))]
    {B : Type*} [CommRing B] [Algebra R B]
    (g : ∀ i, G i →ₐ[R] B)
    (hg : ∀ ⦃i j⦄ (h : i ≤ j) x, g j (f h x) = g i x)
    (hbij : Function.Bijective (DirectLimit.Algebra.lift G
      (fun i j h ↦ f (i := i) (j := j) h) B g hg)) :
    IsDirectedColimit G f B g := by
  refine ⟨fun _ _ _ hij hjk x ↦ DirectedSystem.map_map' (fun {_ _} h ↦ f h) hij hjk x,
    fun _ x ↦ DirectedSystem.map_self' (fun {_ _} h ↦ f h) x, hg, ?_, ?_⟩
  · intro b
    obtain ⟨z, rfl⟩ := hbij.2 b
    induction z using DirectLimit.induction with
    | _ i x => exact ⟨i, x, by simp⟩
  · intro i x hx
    have hz : DirectLimit.Algebra.of G (fun i j h ↦ f (i := i) (j := j) h) i x = 0 :=
      hbij.1 (by simpa [DirectLimit.Algebra.lift_of] using hx)
    have hz' : (⟦⟨i, x⟩⟧ : DirectLimit G (fun i j h ↦ f (i := i) (j := j) h)) = 0 := hz
    exact (DirectLimit.exists_eq_zero (⟨i, x⟩ : Σ i, G i)).mp hz'

/-- Any point of the source of a morphism of schemes has an affine neighbourhood mapping into an
affine open of the target, together with the induced morphism between them. -/
theorem exists_affine_neighborhood_lift
    {S T : Scheme.{u}} (g : T ⟶ S) (t : T) :
    ∃ (U : S.affineOpens) (V : T.affineOpens) (_ : t ∈ V.1)
      (gV : V.1.toScheme ⟶ U.1.toScheme), gV ≫ U.1.ι = V.1.ι ≫ g := by
  obtain ⟨U₀, hU₀, hgt, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := g t) (by simp)
  let U : S.affineOpens := ⟨U₀, hU₀⟩
  obtain ⟨V₀, hV₀, htV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ U₀) (x := t) hgt
  let V : T.affineOpens := ⟨V₀, hV₀⟩
  have hrange : Set.range (V.1.ι ≫ g).base ⊆ Set.range U.1.ι.base := by
    rintro y ⟨x, rfl⟩
    exact ⟨⟨g x.1, hVU x.2⟩, rfl⟩
  exact ⟨U, V, htV, IsOpenImmersion.lift U.1.ι (V.1.ι ≫ g) hrange,
    IsOpenImmersion.lift_fac _ _ _⟩

/-- A ring homomorphism `R ⟶ B` is the colimit of a directed system of homomorphisms `R ⟶ F l` of
finite presentation. -/
private theorem exists_isColimit_finitePresentation {R B : CommRingCat.{u}} (g : R ⟶ B) :
    ∃ (Λ : Type u) (_ : PartialOrder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ)
      (F : Λ ⥤ CommRingCat.{u}) (ι : F ⟶ (Functor.const Λ).obj B) (_ : IsColimit (Cocone.mk B ι))
      (α : (Functor.const Λ).obj R ⟶ F), (∀ l, (α.app l).hom.FinitePresentation) ∧
        ∀ l, α.app l ≫ ι.app l = g := by
  let : Algebra R B := g.hom.toAlgebra
  obtain ⟨Λ, _, _, _, G, _, _, φ, _, σ, hσ, hfp, -, hbij⟩ :=
    Algebra.exists_directedSystem_finitePresentation_lift_bijective R B
  let hc := isDirectedColimit_of_bijective (fun {_ _} h ↦ φ _ _ h) σ hσ hbij
  let F : Λ ⥤ CommRingCat.{u} :=
    { obj i := .of (G i)
      map {i j} h := CommRingCat.ofHom (φ i j (leOfHom h)).toRingHom
      map_id i := by ext x; exact hc.map_id i x
      map_comp h k := by ext x; exact (hc.map_comp (leOfHom h) (leOfHom k) x).symm }
  let ι : F ⟶ (Functor.const Λ).obj B :=
    { app i := CommRingCat.ofHom (σ i).toRingHom
      naturality i j h := by ext x; exact hc.comp (leOfHom h) x }
  have := reflectsColimit_of_reflectsIsomorphisms F (forget CommRingCat)
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, F, ι, isColimitOfReflects
    (forget CommRingCat) (Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun i x y hxy ↦ ?_),
    { app i := CommRingCat.ofHom (algebraMap R (G i))
      naturality i j h := by ext x; exact ((φ _ _ (leOfHom h)).commutes x).symm },
    fun i ↦ show (algebraMap R (G i)).FinitePresentation from
      RingHom.finitePresentation_algebraMap.mpr (hfp i), fun i ↦ ?_⟩
  · obtain ⟨i, y, hy⟩ := hc.jointly_surjective x
    exact ⟨i, y, hy.symm⟩
  · obtain ⟨j, hij, hj⟩ := hc.exists_eq_zero (x - y) (by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy)
    exact ⟨j, homOfLE hij, sub_eq_zero.mp ((map_sub (φ i j hij) x y).symm.trans hj)⟩
  · ext x
    exact (σ i).commutes x

/-- A morphism of affine schemes is the limit of an inverse system, over a nonempty directed
partially ordered set, of morphisms of affine schemes locally of finite presentation over the same
target. -/
theorem exists_directedOrder_affine_limit_presentation
    {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (g : T ⟶ S) :
    ∃ (Λ : Type u) (_ : PartialOrder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ)
      (D : Λᵒᵖ ⥤ Scheme.{u}) (c : Cone D) (_ : IsLimit c) (e : T ≅ c.pt)
      (b : D ⟶ (Functor.const Λᵒᵖ).obj S),
      (∀ l, IsAffine (D.obj l)) ∧ (∀ l, LocallyOfFinitePresentation (b.app l)) ∧
      (∀ l, g = e.hom ≫ c.π.app l ≫ b.app l) := by
  obtain ⟨Λ, _, _, _, F, ι, hι, α, hα, h⟩ := exists_isColimit_finitePresentation g.appTop
  let b : F.op ⋙ Scheme.Spec ⟶ (Functor.const Λᵒᵖ).obj S :=
    { app i := Spec.map (α.app i.unop) ≫ S.isoSpec.inv
      naturality i j f := by
        change Spec.map (F.map f.unop) ≫ Spec.map (α.app j.unop) ≫ S.isoSpec.inv =
          (Spec.map (α.app i.unop) ≫ S.isoSpec.inv) ≫ 𝟙 S
        rw [← Spec.map_comp_assoc, ← α.naturality, Category.comp_id]
        exact congrArg (Spec.map · ≫ S.isoSpec.inv) (Category.id_comp _) }
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, F.op ⋙ Scheme.Spec,
    Scheme.Spec.mapCone (Cocone.mk _ ι).op, isLimitOfPreserves Scheme.Spec hι.op, T.isoSpec, b,
    fun i ↦ inferInstanceAs (IsAffine (Spec (F.obj i.unop))), fun i ↦ ?_, fun i ↦ ?_⟩
  · have : LocallyOfFinitePresentation (Spec.map (α.app i.unop)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 (hα i.unop)
    exact inferInstanceAs (LocallyOfFinitePresentation (Spec.map (α.app i.unop) ≫ S.isoSpec.inv))
  · change g = T.isoSpec.hom ≫ Spec.map (ι.app i.unop) ≫ Spec.map (α.app i.unop) ≫ S.isoSpec.inv
    rw [← Spec.map_comp_assoc, h, ← Category.assoc, Scheme.isoSpec_hom_naturality]
    simp

/-- A morphism of affine schemes is a cofiltered limit of morphisms of affine schemes locally of
finite presentation over the same target. -/
theorem exists_affine_limit_presentation
    {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (g : T ⟶ S) :
    ∃ (J : Type u) (_ : Category.{u} J) (_ : IsCofiltered J)
      (D : J ⥤ Scheme.{u}) (c : Cone D) (_ : IsLimit c) (e : T ≅ c.pt)
      (b : D ⟶ (Functor.const J).obj S),
      (∀ j, IsAffine (D.obj j)) ∧ (∀ j, LocallyOfFinitePresentation (b.app j)) ∧
      (∀ j, g = e.hom ≫ c.π.app j ≫ b.app j) := by
  obtain ⟨Λ, _, _, _, D, c, hc, e, b, hDa, hbp, hfac⟩ :=
    exists_directedOrder_affine_limit_presentation g
  exact ⟨Λᵒᵖ, inferInstance, inferInstance, D, c, hc, e, b, hDa, hbp, hfac⟩

/-- For `g = a ≫ b`, the base change of `f` along `g` is the base change along `a` of the base
change of `f` along `b`. -/
theorem isPullback_baseChangeMap
    {X S T T' : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (b : T' ⟶ S) (a : T ⟶ T') (h : g = a ≫ b) :
    IsPullback
      (pullback.map f g f b (𝟙 X) a (𝟙 S) (by simp) (by simpa using h))
      (pullback.snd f g) (pullback.snd f b) a := by
  apply IsPullback.of_right (t := IsPullback.of_hasPullback f b)
  · simpa [pullback.map, h] using IsPullback.of_hasPullback f g
  · simp [pullback.map]

/-- The base changes of `f : X ⟶ S` along the members of a diagram of schemes over `S`. -/
private def pullbackDiagram {J : Type u} [Category.{u} J] {X S : Scheme.{u}} (f : X ⟶ S)
    (D : J ⥤ Scheme.{u}) (b : D ⟶ (Functor.const J).obj S) : J ⥤ Scheme.{u} where
  obj j := pullback f (b.app j)
  map {i j} h := pullback.map f (b.app i) f (b.app j) (𝟙 X) (D.map h) (𝟙 S) (by simp) (by simp)
  map_id j := by apply pullback.hom_ext <;> simp [pullback.map]
  map_comp h k := by apply pullback.hom_ext <;> simp [pullback.map]

/-- The base change of `f : X ⟶ S` along the vertex of a cone, as a cone over the base changes. -/
private def pullbackDiagramCone {J : Type u} [Category.{u} J] {X S : Scheme.{u}} (f : X ⟶ S)
    (D : J ⥤ Scheme.{u}) (b : D ⟶ (Functor.const J).obj S) (c : Cone D) {g : c.pt ⟶ S}
    (hg : ∀ j, g = c.π.app j ≫ b.app j) : Cone (pullbackDiagram f D b) where
  pt := pullback f g
  π :=
    { app j := pullback.map f g f (b.app j) (𝟙 X) (c.π.app j) (𝟙 S) (by simp) (by simpa using hg j)
      naturality i j h := by
        apply pullback.hom_ext <;> simp [pullbackDiagram, pullback.map] }

/-- A quasi-compact open of a base change to a cofiltered limit of affine schemes is the preimage of
an open at a stage. -/
theorem exists_open_baseChange_of_isLimit
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    (e : T ≅ c.pt) (b : D ⟶ (Functor.const J).obj S)
    (hb : ∀ j, g = e.hom ≫ c.π.app j ≫ b.app j)
    [∀ j, IsAffine (D.obj j)]
    (W : (pullback f g).Opens) (hW : IsCompact (W : Set ↑(pullback f g))) :
    ∃ (j : J) (W' : (pullback f (b.app j)).Opens),
      let q := pullback.map f g f (b.app j) (𝟙 X) (e.hom ≫ c.π.app j) (𝟙 S)
        (by simp) (by simpa [Category.assoc] using hb j)
      q ⁻¹ᵁ W' = W := by
  let a (j : J) : T ⟶ D.obj j := e.hom ≫ c.π.app j
  have ha (j : J) : g = a j ≫ b.app j := by simpa [a] using hb j
  let F := pullbackDiagram f D b
  let cF := pullbackDiagramCone f D b ⟨T, { app := a, naturality i j h := by simp [a] }⟩ ha
  let α : F ⟶ D :=
    { app j := pullback.snd _ _
      naturality i j h := by simp [F, pullbackDiagram, pullback.map] }
  let cT : Cone D :=
    { pt := T
      π := { app := a, naturality i j h := by simp [a] } }
  have hcT : IsLimit cT := IsLimit.ofIsoLimit hc
    (Cone.ext e.symm (fun j ↦ by simp [cT, a]))
  have : IsConnected J := IsCofiltered.isConnected J
  have hcF : IsLimit cF := isLimitOfIsPullbackOfIsConnected α cF cT
    { hom := pullback.snd f g, w j := (pullback.lift_snd _ _ _).symm }
    (fun j ↦ isPullback_baseChangeMap f g (b.app j) (a j) (ha j)) hcT
  have hF {i j : J} (h : i ⟶ j) : IsAffineHom (F.map h) :=
    MorphismProperty.of_isPullback
      (isPullback_baseChangeMap f (b.app i) (b.app j) (D.map h) (by simp)).flip inferInstance
  obtain ⟨j, W', -, hW'⟩ := AlgebraicGeometry.exists_preimage_eq F cF hcF W hW
  exact ⟨j, W', hW'⟩

end DCAG.AlgebraicGeometry.AffineLimitApproximation

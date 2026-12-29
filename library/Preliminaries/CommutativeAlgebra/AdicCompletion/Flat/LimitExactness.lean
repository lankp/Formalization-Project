/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/Flat/LimitExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Logic.Small.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Jacobson.Ring
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.MoreOnAlgebra.Tor.Presentation
public import Preliminaries.CommutativeAlgebra.AdicCompletion.KerEval
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.Coherent.Flat
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.Tor1Vanishing
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.NilpotentIdeal
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Ideal.SmulTop
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.CommutativeAlgebra.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Flat.FibreCriterionNilpotent

/-!
# Exactness of adic completion and of limits of towers of modules

For `R` Noetherian, this file proves that `R → R^∧` is faithfully flat when `I` is contained in
the Jacobson radical, and that completion carries short exact sequences with finite middle term to
short exact sequences. It then gives the auxiliary results for
`flat_limit_and_tensor_limit_of_flat_quotients`: levelwise tensor products of towers, pro-zero
towers of `Tor₁`, Mittag-Leffler towers, and criteria for the induced map on limits of a map of
towers of modules to be injective, surjective or right exact.

## Main results

* `AdicCompletion.faithfullyFlat_of_le_ringJacobson`
-/

@[expose] public section

universe u v

/-- Let `I` be an ideal of a Noetherian ring `R` and let `R^∧` be the `I`-adic completion of `R`.
If `I` is contained in the Jacobson radical of `R`, then the ring map `R → R^∧` is faithfully flat.
In particular, if `(R, 𝔪)` is a Noetherian local ring, then the completion `lim_n R/𝔪ⁿ` is
faithfully flat over `R`. -/
@[stacks 00MC "Stated as the class `Module.FaithfullyFlat R (AdicCompletion I R)`, the shape of the
flatness half `AdicCompletion.flat_of_isNoetherian`; the `in particular` is the case `I = 𝔪`. See
the module docstring.", ega "0 7.3.5" "(a) => (b)", sga "1 IV 3.2" "if direction", sga "1 IV 3.1"
  "flatness, I ⊆ rad", sga "3 VIIB 5.5.2" "partial"]
public theorem AdicCompletion.faithfullyFlat_of_le_ringJacobson {R : Type*} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≤ Ring.jacobson R) :
    Module.FaithfullyFlat R (AdicCompletion I R) := by
  rw [Module.faithfullyFlat_iff]
  refine ⟨AdicCompletion.flat_of_isNoetherian I, fun {m} hm => ?_⟩
  refine smul_top_ne_top_of_surjective m
    (f := (AdicCompletion.evalOneₐ I).toLinearMap) (AdicCompletion.evalOneₐ_surjective I) ?_
  rw [ne_eq, smul_top_quotient_eq_top_iff,
    sup_eq_left.mpr (hI.trans (Ring.jacobson_le_of_isMaximal m))]
  exact hm.ne_top

/-! For an ideal `I` of a Noetherian ring `R`, completion preserves injectivity of a map into a
finite module (`AdicCompletion.map_injective`), carries a short exact sequence of finite modules
to a short exact sequence (together with `AdicCompletion.map_surjective` and
`AdicCompletion.map_exact`), and satisfies `M^∧ = M ⊗_R R^∧` for finite `M`
(`AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian`). -/

add_to_stacks 00MA "(1), and the injectivity half of (2)" AdicCompletion.map_injective
add_to_stacks 00MA "(2): surjectivity of the completed second map"
  AdicCompletion.map_surjective
add_to_ega "0 7.3.1" "v̂ surjective" AdicCompletion.map_surjective
add_to_stacks 00MA "(2): exactness in the middle of the completed sequence"
  AdicCompletion.map_exact
add_to_sga "3 VIIB 5.5.2" "partial" AdicCompletion.map_exact
add_to_ega "0 7.3.3" "partial" AdicCompletion.map_exact
add_to_ega "0 7.3.1" "Noetherian, finite mods" AdicCompletion.map_exact
add_to_stacks 00MA "(3)" AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian
add_to_ega "0 7.3.3" AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian
add_to_ega "0 7.7.8" "B = Â" AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian

/-! Part (1) of Stacks 00MB, that for a Noetherian ring `R` and any ideal `I` the canonical ring
map `R → R^∧` is flat, is Mathlib's instance `AdicCompletion.flat_of_isNoetherian`. -/

add_to_stacks 00MB "(1)" AdicCompletion.flat_of_isNoetherian
add_to_sga "1 IV 3.1" AdicCompletion.flat_of_isNoetherian
add_to_sga "3 VIIB 5.5.2" "flatness of Â over A" AdicCompletion.flat_of_isNoetherian
add_to_ega "0 7.3.3" AdicCompletion.flat_of_isNoetherian
add_to_ega "IV 7.8.3" "(v)" AdicCompletion.flat_of_isNoetherian
add_to_ega "IV 8.11.4" "partial" AdicCompletion.flat_of_isNoetherian

section FlatLimit

set_option maxRecDepth 4096

open CategoryTheory CategoryTheory.Limits

/-- Tensor a tower levelwise with a fixed module. -/
private abbrev tensorTower {A : Type u} [CommRing A]
    (Q : ModuleCat.{u} A) (M : ℕᵒᵖ ⥤ ModuleCat.{u} A) :
    ℕᵒᵖ ⥤ ModuleCat.{u} A :=
  M ⋙ (MonoidalCategory.tensoringLeft (ModuleCat.{u} A)).obj Q

/-- Surjective transition maps stay surjective after levelwise tensoring. -/
private theorem tensorTower_successor_surjective
    {A : Type u} [CommRing A] (Q : ModuleCat.{u} A)
    (M : ℕᵒᵖ ⥤ ModuleCat.{u} A)
    (hsurj : ∀ n : ℕ, Function.Surjective
      (M.map (homOfLE (Nat.le_succ n)).op))
    (n : ℕ) : Function.Surjective
      ((tensorTower Q M).map (homOfLE (Nat.le_succ n)).op) := by
  change Function.Surjective
    (LinearMap.lTensor (Q : Type u) (M.map (homOfLE (Nat.le_succ n)).op).hom)
  exact LinearMap.lTensor_surjective _ (hsurj n)

/-- Tensoring with a finite free module is a finite product. -/
private noncomputable def finiteFreeTensorEquiv
    {A : Type u} [CommRing A] (r : ℕ) (N : ModuleCat.{u} A) :
    TensorProduct A (Fin r → A) N ≃ₗ[A] (Fin r → N) :=
  TensorProduct.comm A (Fin r → A) N ≪≫ₗ
    TensorProduct.piScalarRight A A N (Fin r)

/-- The finite free tensor identification commutes with maps in the second factor. -/
private theorem finiteFreeTensorEquiv_natural
    {A : Type u} [CommRing A] (r : ℕ)
    (N P : ModuleCat.{u} A) (f : N ⟶ P)
    (x : TensorProduct A (Fin r → A) N) :
    finiteFreeTensorEquiv r P (LinearMap.lTensor (Fin r → A) f.hom x) =
      fun i => f (finiteFreeTensorEquiv r N x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a n => ext; simp [finiteFreeTensorEquiv, TensorProduct.piScalarRightHom_tmul]
  | add x y hx hy => ext; simp [map_add, hx, hy]

/-- Surjectivity of the successor maps gives surjectivity of every transition map
in a tower of modules. -/
private theorem transition_surjective
    {A : Type u} [CommRing A] (M : ℕᵒᵖ ⥤ ModuleCat.{u} A)
    (hsurj : ∀ n : ℕ, Function.Surjective
      (M.map (homOfLE (Nat.le_succ n)).op))
    {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (M.map (homOfLE h).op) := by
  induction n, h using Nat.le_induction with
  | base =>
      rw [show (homOfLE (le_refl m)).op = 𝟙 (Opposite.op m) from
        Subsingleton.elim _ _, M.map_id]
      exact fun x => ⟨x, rfl⟩
  | @succ n h ih =>
      have heq : ((homOfLE (Nat.le_succ n)).op : Opposite.op (n + 1) ⟶
          Opposite.op n) ≫ (homOfLE h).op =
          (homOfLE (h.trans (Nat.le_succ n))).op := Subsingleton.elim _ _
      rw [← heq, M.map_comp]
      exact ih.comp (hsurj n)

/-- The tower of levelwise lifts of one element of an inverse limit. -/
private noncomputable def fiberTower
    {A : Type u} [CommRing A] {F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (α : F ⟶ G) (g : (limit G : ModuleCat.{u} A)) : ℕᵒᵖ ⥤ Type u where
  obj i := {x : F.obj i // (α.app i) x = (limit.π G i) g}
  map {i j} f := ↾fun x => ⟨(F.map f) x.1, by
    calc
      (α.app j) ((F.map f) x.1) = (G.map f) ((α.app i) x.1) := by
        have h := congrArg (fun k : F.obj i ⟶ G.obj j => k x.1) (α.naturality f)
        exact h
      _ = (G.map f) ((limit.π G i) g) := by rw [x.2]
      _ = (limit.π G j) g := by
        have h := congrArg (fun k : (limit G : ModuleCat.{u} A) ⟶ G.obj j => k g)
          (limit.w G f)
        exact h⟩
  map_id i := by
    ext x
    simp
  map_comp f h := by
    ext x
    simp

/-- The fiber tower is Mittag--Leffler when the homology of a preceding
surjective tower is pro-zero. Only the fibres over the chosen limit point need
to be nonempty; the map itself need not be pointwise surjective. -/
private theorem fiberTower_isMittagLeffler_of_prozero_homology
    {A : Type u} [CommRing A] {H F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (β : H ⟶ F) (α : F ⟶ G) (g₀ : (limit G : ModuleCat.{u} A))
    (hcomp : ∀ i, β.app i ≫ α.app i = 0)
    (hHsurj : ∀ n : ℕ, Function.Surjective
      (H.map (homOfLE (Nat.le_succ n)).op))
    (hne : ∀ i : ℕᵒᵖ, ∃ x : F.obj i, (α.app i) x = (limit.π G i) g₀)
    (hhomzero : ∀ n : ℕ, ∃ (m : ℕ) (h : n ≤ m),
      ∀ x : F.obj (Opposite.op m),
        (α.app (Opposite.op m)) x = 0 →
        ∃ y : H.obj (Opposite.op n),
          (β.app (Opposite.op n)) y = (F.map (homOfLE h).op) x) :
    (fiberTower α g₀).IsMittagLeffler := by
  let E := fiberTower α g₀
  apply (CategoryTheory.Functor.isMittagLeffler_iff_subset_range_comp E).2
  intro i
  obtain ⟨m, h, hhom⟩ := hhomzero i.unop
  let f : Opposite.op m ⟶ i := (homOfLE h).op
  refine ⟨Opposite.op m, f, ?_⟩
  intro k g
  rintro z ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := hne k
  let w : E.obj k := ⟨a, ha⟩
  have hnatα (v : F.obj k) :
      (α.app (Opposite.op m)) ((F.map g) v) =
        (G.map g) ((α.app k) v) :=
    congrArg (fun q : F.obj k ⟶ G.obj (Opposite.op m) => q v) (α.naturality g)
  have hw : (G.map g) ((limit.π G k) g₀) =
      (limit.π G (Opposite.op m)) g₀ :=
    congrArg (fun q : (limit G : ModuleCat.{u} A) ⟶ G.obj (Opposite.op m) => q g₀)
      (limit.w G g)
  have hαw : (α.app (Opposite.op m)) ((F.map g) w.1) =
      (limit.π G (Opposite.op m)) g₀ := by rw [hnatα, w.2, hw]
  have hd : (α.app (Opposite.op m)) (x.1 - (F.map g) w.1) = 0 := by
    rw [map_sub, x.2, hαw, sub_self]
  obtain ⟨b, hb⟩ := hhom (x.1 - (F.map g) w.1) hd
  have hk : i.unop ≤ k.unop := h.trans (leOfHom g.unop)
  have hs : Function.Surjective (H.map (g ≫ f)) := by
    rw [show g ≫ f = (homOfLE hk).op from Subsingleton.elim _ _]
    exact transition_surjective H hHsurj hk
  obtain ⟨c, hc⟩ := hs b
  have hβzero : (α.app k) ((β.app k) c) = 0 := by
    simpa using congrArg (fun q : H.obj k ⟶ G.obj k => q c) (hcomp k)
  have hnatβ : (F.map (g ≫ f)) ((β.app k) c) =
      (β.app i) ((H.map (g ≫ f)) c) :=
    (congrArg (fun q : H.obj k ⟶ F.obj i => q c) (β.naturality (g ≫ f))).symm
  refine ⟨⟨w.1 + (β.app k) c, ?_⟩, ?_⟩
  · rw [map_add, w.2, hβzero, add_zero]
  · apply Subtype.ext
    change (F.map (g ≫ f)) (w.1 + (β.app k) c) = (F.map f) x.1
    rw [map_add, hnatβ, hc, hb, map_sub, F.map_comp]
    simp only [comp_apply]
    abel

/-- A section of the fiber tower over `g` gives a preimage of `g` under the map on limits. -/
private theorem limMap_eq_of_fiberTower_section
    {A : Type u} [CommRing A] {F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (α : F ⟶ G) (g : (limit G : ModuleCat.{u} A)) (σ : (fiberTower α g).sections) :
    ∃ x : (limit F : ModuleCat.{u} A), (limMap α) x = g := by
  let τ : (F ⋙ forget (ModuleCat.{u} A)).sections :=
    ⟨fun i => (σ.val i).val, fun f => congrArg Subtype.val (σ.property f)⟩
  let e := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{u} A)) (limit.isLimit F))
  let x : (limit F : ModuleCat.{u} A) := e.symm τ
  refine ⟨x, ?_⟩
  apply Concrete.limit_ext G
  intro i
  have hπ : (limit.π F i) x = τ.val i := by
    have h := Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (ModuleCat.{u} A)) (limit.isLimit F)) τ i
    simp only [Functor.mapCone_π_app, limit.cone_π] at h
    exact h
  calc
    (limit.π G i) ((limMap α) x) = (α.app i) ((limit.π F i) x) :=
      congrArg (fun k : (limit F : ModuleCat.{u} A) ⟶ G.obj i => k x) (limMap_π α i)
    _ = (limit.π G i) g := by rw [hπ]; exact (σ.val i).property

/-- Compatible pointwise lifts glue to a lift in the inverse limit when the
preceding tower is surjective and the intervening homology is pro-zero. -/
private theorem limMap_lift_of_prozero_homology
    {A : Type u} [CommRing A] {H F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (β : H ⟶ F) (α : F ⟶ G) (g : (limit G : ModuleCat.{u} A))
    (hcomp : ∀ i, β.app i ≫ α.app i = 0)
    (hHsurj : ∀ n : ℕ, Function.Surjective
      (H.map (homOfLE (Nat.le_succ n)).op))
    (hne : ∀ i : ℕᵒᵖ, ∃ x : F.obj i, (α.app i) x = (limit.π G i) g)
    (hhomzero : ∀ n : ℕ, ∃ (m : ℕ) (h : n ≤ m),
      ∀ x : F.obj (Opposite.op m),
        (α.app (Opposite.op m)) x = 0 →
        ∃ y : H.obj (Opposite.op n),
          (β.app (Opposite.op n)) y = (F.map (homOfLE h).op) x) :
    ∃ x : (limit F : ModuleCat.{u} A), (limMap α) x = g := by
  let E := fiberTower α g
  have hML : E.IsMittagLeffler :=
    fiberTower_isMittagLeffler_of_prozero_homology β α g hcomp hHsurj hne hhomzero
  have hne : ∀ i, Nonempty (E.obj i) := by
    intro i
    obtain ⟨x, hx⟩ := hne i
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨σ⟩ := nonempty_sections_of_isMittagLeffler hML hne
  exact limMap_eq_of_fiberTower_section α g σ

/-- A levelwise surjection induces a surjection on limits if the homology of a
surjective preceding tower eventually vanishes at every fixed level. -/
private theorem limMap_surjective_of_prozero_homology
    {A : Type u} [CommRing A] {H F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (β : H ⟶ F) (α : F ⟶ G)
    (hcomp : ∀ i, β.app i ≫ α.app i = 0)
    (hHsurj : ∀ n : ℕ, Function.Surjective
      (H.map (homOfLE (Nat.le_succ n)).op))
    (hpoint : ∀ n : ℕ, Function.Surjective (α.app (Opposite.op n)))
    (hhomzero : ∀ n : ℕ, ∃ (m : ℕ) (h : n ≤ m),
      ∀ x : F.obj (Opposite.op m),
        (α.app (Opposite.op m)) x = 0 →
        ∃ y : H.obj (Opposite.op n),
          (β.app (Opposite.op n)) y = (F.map (homOfLE h).op) x) :
    Function.Surjective (limMap α) := fun g =>
  limMap_lift_of_prozero_homology β α g hcomp hHsurj (fun i => hpoint i.unop _) hhomzero

/-- A kernel tower with eventually zero transition maps has no nonzero
element in the kernel of the induced limit map. -/
private theorem limMap_injective_of_prozero_kernel
    {A : Type u} [CommRing A] {F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (α : F ⟶ G)
    (hkerzero : ∀ n : ℕ, ∃ (m : ℕ) (h : n ≤ m),
      ∀ x : F.obj (Opposite.op m),
        (α.app (Opposite.op m)) x = 0 →
        (F.map (homOfLE h).op) x = 0) :
    Function.Injective (limMap α) := by
  intro x y hxy
  apply Concrete.limit_ext F
  intro i
  obtain ⟨m, h, hz⟩ := hkerzero i.unop
  have hw (z : (limit F : ModuleCat.{u} A)) :
      (F.map (homOfLE h).op) ((limit.π F (Opposite.op m)) z) =
        (limit.π F i) z :=
    congrArg (fun k : (limit F : ModuleCat.{u} A) ⟶ F.obj i => k z) (limit.w F (homOfLE h).op)
  have hk : (α.app (Opposite.op m))
      ((limit.π F (Opposite.op m)) x - (limit.π F (Opposite.op m)) y) = 0 := by
    rw [map_sub]
    have hx := congrArg
      (fun z : (limit G : ModuleCat.{u} A) => (limit.π G (Opposite.op m)) z) hxy
    have hπ (z : (limit F : ModuleCat.{u} A)) :
        (α.app (Opposite.op m)) ((limit.π F (Opposite.op m)) z) =
          (limit.π G (Opposite.op m)) ((limMap α) z) :=
      (congrArg (fun k : (limit F : ModuleCat.{u} A) ⟶ G.obj (Opposite.op m) => k z)
        (limMap_π α (Opposite.op m))).symm
    rw [hπ, hπ, hx, sub_self]
  have hd := hz _ hk
  rwa [map_sub, hw, hw, sub_eq_zero] at hd

end FlatLimit

end

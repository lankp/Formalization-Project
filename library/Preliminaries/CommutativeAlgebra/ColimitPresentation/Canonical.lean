/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ColimitPresentation/Canonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAt
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# An algebra as the colimit of the algebras of finite presentation over it

## Main results

* `CommRingCat.isFiltered_costructuredArrow_and_isDenseAt_finitePresentation`: the `R`-algebras of
  finite presentation over an `R`-algebra `A` form a filtered category with colimit `A`.

## References

* [Stacks Project, Tag 0BUF](https://stacks.math.columbia.edu/tag/0BUF)
-/

@[expose] public section

universe w v u

namespace DCAG.ColimitPresentation.FPSubalgebras

open CategoryTheory Limits TensorProduct

/-! ### Filtered cocones of commutative rings are detected on underlying sets -/

section Reflect

variable {J : Type v} [Category.{w} J] {F : J ⥤ CommRingCat.{u}} {c : Cocone F}

/-- Joint surjectivity of the legs of `c`, read off from the underlying cocone of sets. -/
private lemma exists_surj (ht : IsColimit ((forget CommRingCat.{u}).mapCocone c)) (x : c.pt) :
    ∃ (j : J) (a : F.obj j), c.ι.app j a = x :=
  Types.jointly_surjective_of_isColimit ht x

/-- Two elements of the tip of a filtered cocone come from a common object. -/
private lemma exists_pair [IsFiltered J]
    (ht : IsColimit ((forget CommRingCat.{u}).mapCocone c)) (x y : c.pt) :
    ∃ (j : J) (a b : F.obj j), c.ι.app j a = x ∧ c.ι.app j b = y := by
  obtain ⟨j₁, a, ha⟩ := exists_surj ht x
  obtain ⟨j₂, b, hb⟩ := exists_surj ht y
  exact ⟨IsFiltered.max j₁ j₂, F.map (IsFiltered.leftToMax j₁ j₂) a,
    F.map (IsFiltered.rightToMax j₁ j₂) b,
    by rw [← ha, ← c.w (IsFiltered.leftToMax j₁ j₂), CommRingCat.comp_apply],
    by rw [← hb, ← c.w (IsFiltered.rightToMax j₁ j₂), CommRingCat.comp_apply]⟩

private lemma desc_fac (ht : IsColimit ((forget CommRingCat.{u}).mapCocone c))
    (s : Cocone F) (j : J) (a : F.obj j) :
    ht.desc ((forget CommRingCat.{u}).mapCocone s) (c.ι.app j a) = s.ι.app j a :=
  congr($(ht.fac ((forget CommRingCat.{u}).mapCocone s) j) a)

/-- The map of sets descending a filtered cocone of commutative rings is a ring map: any two
elements of the tip come from a common object of the index category. -/
private def descRingHom [IsFiltered J]
    (ht : IsColimit ((forget CommRingCat.{u}).mapCocone c)) (s : Cocone F) :
    (c.pt : Type u) →+* (s.pt : Type u) where
  toFun := ht.desc ((forget CommRingCat.{u}).mapCocone s)
  map_one' := by
    rw [show (1 : c.pt) = c.ι.app IsFiltered.nonempty.some 1 from (map_one _).symm,
      desc_fac ht s, map_one]
  map_mul' x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_pair ht x y
    simp only [← map_mul, desc_fac ht s]
  map_zero' := by
    rw [show (0 : c.pt) = c.ι.app IsFiltered.nonempty.some 0 from (map_zero _).symm,
      desc_fac ht s, map_zero]
  map_add' x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_pair ht x y
    simp only [← map_add, desc_fac ht s]

/-- A filtered cocone in `CommRingCat` whose underlying cocone of sets is colimiting is itself
colimiting.  There is no smallness hypothesis on the index category `J`. -/
private def isColimitOfIsColimitForget [IsFiltered J]
    (ht : IsColimit ((forget CommRingCat.{u}).mapCocone c)) : IsColimit c where
  desc s := CommRingCat.ofHom (descRingHom ht s)
  fac s j := by ext a; exact desc_fac ht s j a
  uniq s m hm := by
    ext x
    obtain ⟨j, a, rfl⟩ := exists_surj ht x
    rw [show (CommRingCat.ofHom (descRingHom ht s)) (c.ι.app j a) = s.ι.app j a from
      desc_fac ht s j a, ← hm j, CommRingCat.comp_apply]

end Reflect

/-! ### The index category -/

/-- Being of finite presentation over `R`, as a property of objects of `Under R`. -/
private abbrev fpUnder (R : CommRingCat.{u}) : ObjectProperty (Under R) :=
  fun B ↦ B.hom.hom.FinitePresentation

section Index

variable {R : CommRingCat.{u}} {A : Under R}

/-- The object `B → A` of the index category attached to a finitely presented `R`-algebra `B`
together with an `R`-algebra map to `A`. -/
private def objOf (B : Type u) [CommRing B] [Algebra R B]
    (hB : Algebra.FinitePresentation R B) (f : B →ₐ[R] A) :
    CostructuredArrow (fpUnder R).ι A :=
  let Y₀ : (fpUnder R).FullSubcategory :=
    ⟨CommRingCat.mkUnder R B,
      (RingHom.finitePresentation_algebraMap (A := (R : Type u)) (B := B)).mpr hB⟩
  CostructuredArrow.mk (Y := Y₀) (show (fpUnder R).ι.obj Y₀ ⟶ A from f.toUnder)

/-- A morphism of the index category out of `X`, given by an `R`-algebra map over `A`. -/
private def homMkOf {X : CostructuredArrow (fpUnder R).ι A} {C : Type u} [CommRing C]
    [Algebra R C] (hC : Algebra.FinitePresentation R C) (g : C →ₐ[R] A)
    (u : (X.left.obj : Type u) →ₐ[R] C)
    (hu : ∀ x : (X.left.obj : Type u), g (u x) = CommRingCat.toAlgHom X.hom x) :
    X ⟶ objOf C hC g :=
  CostructuredArrow.homMk
    (ObjectProperty.homMk (show X.left.obj ⟶ CommRingCat.mkUnder R C from u.toUnder))
    (by ext x; exact hu x)

/-- The `R`-algebra map underlying a morphism of the index category. -/
private def homAlgHom {X Y : CostructuredArrow (fpUnder R).ι A} (σ : X ⟶ Y) :
    (X.left.obj : Type u) →ₐ[R] (Y.left.obj : Type u) :=
  CommRingCat.toAlgHom ((fpUnder R).ι.map σ.left)

/-- An object of the index category is a finitely presented `R`-algebra. -/
private lemma algebra_finitePresentation (X : CostructuredArrow (fpUnder R).ι A) :
    Algebra.FinitePresentation (R : Type u) (X.left.obj : Type u) := X.left.property

/-- A morphism of the index category is a map over `A`. -/
private lemma hom_homAlgHom {X Y : CostructuredArrow (fpUnder R).ι A} (σ : X ⟶ Y)
    (x : (X.left.obj : Type u)) :
    CommRingCat.toAlgHom Y.hom (homAlgHom σ x) = CommRingCat.toAlgHom X.hom x :=
  congr($(CostructuredArrow.w σ).right x)

private lemma homAlgHom_comp {X Y Z : CostructuredArrow (fpUnder R).ι A} (σ : X ⟶ Y) (f : Y ⟶ Z) :
    homAlgHom (σ ≫ f) = (homAlgHom f).comp (homAlgHom σ) := rfl

/-- Morphisms of the index category are determined by the algebra maps underlying them. -/
private lemma hom_ext {X Y : CostructuredArrow (fpUnder R).ι A} {σ τ : X ⟶ Y}
    (h : homAlgHom σ = homAlgHom τ) : σ = τ := by
  ext x; exact congr($h x)

/-- **The heart of the proof.** Finitely many relations `x i = y i` between elements of an object
`B → A` of the index category that hold in `A` hold already in an object of the index category
under `B`: divide `B` by the ideal `I` generated by the differences.  `B ⧸ I` is again of finite
presentation over `R` because `I` is finitely generated, and `B → A` kills `I`, hence factors
through `B ⧸ I`.

Both halves of the theorem rest on this: filteredness on the relations `σ xᵢ = τ xᵢ` at a finite
set of algebra generators `xᵢ` for a pair of parallel arrows `σ, τ`, and being a colimit on the
single relation `x = y` witnessing that an element of the colimit dies in `A`. -/
private lemma exists_hom_forall_map_eq {Y : CostructuredArrow (fpUnder R).ι A} {ι : Type*}
    [Finite ι] (x y : ι → (Y.left.obj : Type u))
    (h : ∀ i, CommRingCat.toAlgHom Y.hom (x i) = CommRingCat.toAlgHom Y.hom (y i)) :
    ∃ (Z : CostructuredArrow (fpUnder R).ι A) (f : Y ⟶ Z),
      ∀ i, homAlgHom f (x i) = homAlgHom f (y i) := by
  have := algebra_finitePresentation Y
  let I : Ideal (Y.left.obj : Type u) := Ideal.span (Set.range fun i ↦ x i - y i)
  have hker : ∀ a ∈ I, (CommRingCat.toAlgHom Y.hom : (Y.left.obj : Type u) →ₐ[R] A) a = 0 :=
    fun a ha ↦ RingHom.mem_ker.1 <| Ideal.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
      simpa [RingHom.mem_ker, sub_eq_zero] using h i) ha
  have hC : Algebra.FinitePresentation (R : Type u) ((Y.left.obj : Type u) ⧸ I) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  refine ⟨objOf _ hC (Ideal.Quotient.liftₐ I _ hker),
    homMkOf hC _ (Ideal.Quotient.mkₐ R I) fun z ↦ rfl, fun i ↦ ?_⟩
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2 (Ideal.subset_span ⟨i, rfl⟩)

private lemma isFiltered_costructuredArrow (A : Under R) :
    IsFiltered (CostructuredArrow (fpUnder R).ι A) where
  nonempty := ⟨objOf (R : Type u) inferInstance (Algebra.ofId R A)⟩
  cocone_objs X Y := by
    have := algebra_finitePresentation X
    have := algebra_finitePresentation Y
    have hT : Algebra.FinitePresentation (R : Type u)
        ((X.left.obj : Type u) ⊗[(R : Type u)] (Y.left.obj : Type u)) :=
      Algebra.FinitePresentation.trans (R : Type u) (X.left.obj : Type u) _
    exact ⟨objOf _ hT (Algebra.TensorProduct.lift
        (CommRingCat.toAlgHom X.hom : (X.left.obj : Type u) →ₐ[R] A)
        (CommRingCat.toAlgHom Y.hom : (Y.left.obj : Type u) →ₐ[R] A)
        fun _ _ ↦ Commute.all _ _),
      homMkOf hT _ Algebra.TensorProduct.includeLeft (fun x ↦ by simp),
      homMkOf hT _ Algebra.TensorProduct.includeRight (fun x ↦ by simp), trivial⟩
  cocone_maps X Y σ τ := by
    have := algebra_finitePresentation X
    obtain ⟨g, hg⟩ := Algebra.FiniteType.out (R := (R : Type u)) (A := (X.left.obj : Type u))
    obtain ⟨Z, f, hf⟩ := exists_hom_forall_map_eq (Y := Y)
      (x := fun i : g ↦ homAlgHom σ i.1) (y := fun i : g ↦ homAlgHom τ i.1)
      fun i ↦ (hom_homAlgHom σ i.1).trans (hom_homAlgHom τ i.1).symm
    exact ⟨Z, f, hom_ext <| by
      rw [homAlgHom_comp, homAlgHom_comp]
      exact AlgHom.ext_of_adjoin_eq_top hg fun z hz ↦ hf ⟨z, hz⟩⟩

/-- Every element of `A` is the image of an element of a finitely presented `R`-algebra over `A`:
use `R[X] → A`, `X ↦ a`. -/
private lemma exists_lift (a : (A : Type u)) :
    ∃ (X : CostructuredArrow (fpUnder R).ι A) (t : (X.left.obj : Type u)),
      a = CommRingCat.toAlgHom X.hom t :=
  ⟨objOf (Polynomial (R : Type u)) inferInstance (Polynomial.aeval a), Polynomial.X,
    (Polynomial.aeval_X a).symm⟩

/-- Two elements of an object of the index category with the same image in `A` are identified
already by a morphism of the index category out of it. -/
private lemma exists_coeq (X : CostructuredArrow (fpUnder R).ι A) (x y : (X.left.obj : Type u))
    (hxy : CommRingCat.toAlgHom X.hom x = CommRingCat.toAlgHom X.hom y) :
    ∃ (Z : CostructuredArrow (fpUnder R).ι A) (f : X ⟶ Z), homAlgHom f x = homAlgHom f y := by
  obtain ⟨Z, f, hf⟩ := exists_hom_forall_map_eq (x := fun _ : Unit ↦ x) (y := fun _ ↦ y)
    fun _ ↦ hxy
  exact ⟨Z, f, hf ()⟩

/-! ### `A` is the colimit of the finitely presented `R`-algebras over it -/

private lemma isDenseAt_finitePresentation (A : Under R) : (fpUnder R).ι.isDenseAt A := by
  have := isFiltered_costructuredArrow A
  have := IsFiltered.isConnected (CostructuredArrow (fpUnder R).ι A)
  exact ⟨isColimitOfReflects (Under.forget R) (isColimitOfIsColimitForget
    (Types.FilteredColimit.isColimitOf' _ _ (fun a ↦ exists_lift a)
      fun X x y hxy ↦ exists_coeq X x y hxy))⟩

end Index

/-- Let `R → A` be a ring map and let `𝓘 = CostructuredArrow P.ι A` be the category of
`R`-algebra maps `A' → A` with `A'` of finite presentation over `R`. Then `𝓘` is filtered,
and `A` is the colimit of the `A'` over `𝓘`, via the tautological cocone whose leg at
`A' → A` is that map (which is what `Functor.isDenseAt` asserts). -/
@[stacks 0BUF "The category `𝓘` is `CostructuredArrow P.ι A` for `P` the property of being
of finite presentation over `R`, and \"the colimit of the `A'` is `A`\" is
`P.ι.isDenseAt A`, which pins the colimit cocone to the tautological one. No smallness
device is needed.", ega "IV 1.9.3.1" "more general"]
public theorem _root_.CommRingCat.isFiltered_costructuredArrow_and_isDenseAt_finitePresentation
    {R : CommRingCat.{u}} (A : Under R) :
    IsFiltered (CostructuredArrow
        (ObjectProperty.ι fun B : Under R ↦ B.hom.hom.FinitePresentation) A) ∧
      (ObjectProperty.ι fun B : Under R ↦ B.hom.hom.FinitePresentation).isDenseAt A :=
  ⟨isFiltered_costructuredArrow A, isDenseAt_finitePresentation A⟩

end DCAG.ColimitPresentation.FPSubalgebras

open CategoryTheory Limits

namespace CommRingCat

end CommRingCat

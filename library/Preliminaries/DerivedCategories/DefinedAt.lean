/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/DefinedAt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.MorphismProperty.Comma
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
public import Preliminaries.Categories.EssentiallyConstant.Transport
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Filtered.Basic
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Objects at which a derived functor is defined

Let `F : 𝒟 ⥤ 𝒟'` be a functor and `W` a class of morphisms of `𝒟`.

## Main definitions

* `CategoryTheory.Functor.IsRightDerivedValueAt`: a cocone on the ind-object `(X ⟶ X') ↦ F(X')`,
  over the morphisms in `W`, that exhibits its vertex as `RF(X)`.
* `CategoryTheory.Functor.IsLeftDerivedValueAt`: the dual notion for `LF`.
* `CategoryTheory.Functor.IsRightDerivable`: `RF` is defined at every object.
* `CategoryTheory.Functor.ComputesRightDerived`: `F(X) ⟶ RF(X)` is an isomorphism.
* `CategoryTheory.Functor.ComputesLeftDerived`: `LF(X) ⟶ F(X)` is an isomorphism.
* `CategoryTheory.MorphismProperty.underEquivStructuredArrow`: two descriptions of the category of
  morphisms `X ⟶ X'` in `W`.
* `CategoryTheory.Functor.IsRightDerivedValueAt.isColimit`: a value of `RF` is a colimit of the
  ind-object.

## References

* [Stacks Project, Tag 05PU](https://stacks.math.columbia.edu/tag/05PU)
* [Stacks Project, Tag 05S9](https://stacks.math.columbia.edu/tag/05S9)
* [Stacks Project, Tag 05SV](https://stacks.math.columbia.edu/tag/05SV)
* [Stacks Project, Tag 05SX](https://stacks.math.columbia.edu/tag/05SX)
-/

section

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']

/-- **Stacks 05S9(1)**. The cocone `c` on the ind-object
`X/W ⟶ 𝒟'`, `(s : X ⟶ X') ↦ F(X')`
exhibits its vertex `c.pt` as a *value of the right derived functor `RF` at `X`*: the ind-object
is essentially constant with value `c.pt`, i.e. there are an index `s₀` and a section
`r : c.pt ⟶ F(X'₀)` of the coprojection at `s₀` such that every transition morphism of the
ind-object factors through `r` after enlarging the index.

Accordingly, `RF` *is defined at* `X` means `∃ c, F.IsRightDerivedValueAt W X c`, and the value
`RF(X)` is `c.pt`. -/
@[stacks 05S9, sga "4 XVII 1.2.1" "(ii)", sga "4 XVII 5.5.5" "right derivable at K"]
public def IsRightDerivedValueAt (F : D ⥤ D') (W : MorphismProperty D) (X : D)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)) : Prop :=
  ∃ (s₀ : W.Under ⊤ X) (r : c.pt ⟶ F.obj s₀.right),
    r ≫ c.ι.app s₀ = 𝟙 c.pt ∧
      ∀ s : W.Under ⊤ X, ∃ (t : W.Under ⊤ X) (u : s ⟶ t) (v : s₀ ⟶ t),
        F.map u.right = c.ι.app s ≫ r ≫ F.map v.right

/-- **Stacks 05S9(2)**. The cone `c` on the pro-object
`W/X ⟶ 𝒟'`, `(s : X' ⟶ X) ↦ F(X')`
exhibits its vertex `c.pt` as a *value of the left derived functor `LF` at `X`*: the pro-object
is essentially constant with value `c.pt`, i.e. there are an index `s₀` and a retraction
`r : F(X'₀) ⟶ c.pt` of the projection at `s₀` such that every transition morphism of the
pro-object factors through `r` after refining the index.

Accordingly, `LF` *is defined at* `X` means `∃ c, F.IsLeftDerivedValueAt W X c`, and the value
`LF(X)` is `c.pt`. -/
@[stacks 05S9, sga "4 XVII 5.5.5" "left derivable at K"]
public def IsLeftDerivedValueAt (F : D ⥤ D') (W : MorphismProperty D) (X : D)
    (c : Cone (MorphismProperty.Over.forget W ⊤ X ⋙ Over.forget X ⋙ F)) : Prop :=
  ∃ (s₀ : W.Over ⊤ X) (r : F.obj s₀.left ⟶ c.pt),
    c.π.app s₀ ≫ r = 𝟙 c.pt ∧
      ∀ s : W.Over ⊤ X, ∃ (t : W.Over ⊤ X) (u : t ⟶ s) (v : t ⟶ s₀),
        F.map u.left = F.map v.left ≫ r ≫ c.π.app s

end CategoryTheory.Functor

end

end

section

@[expose] public section

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']

/-- **Stacks 05SV(1)**. `F` is *right derivable* with respect to `W`, equivalently the right
derived functor `RF` is *everywhere defined*: `RF` is defined at every object `X` of `𝒟`, i.e.
every `X` carries a cocone on the ind-object `X/W ⟶ 𝒟'`, `(s : X ⟶ X') ↦ F(X')` exhibiting its
vertex as a value `RF(X)` in the sense of `CategoryTheory.Functor.IsRightDerivedValueAt`. -/
@[stacks 05SV, sga "4 XVII 1.2.1" "(iii)"]
public abbrev IsRightDerivable (F : D ⥤ D') (W : MorphismProperty D) : Prop :=
  ∀ X : D, ∃ c, F.IsRightDerivedValueAt W X c

end CategoryTheory.Functor

end

end

section

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']

/-- **Stacks 05SX(1)**. The object `X` of `𝒟` *computes* the right derived functor `RF` of
`F : 𝒟 ⥤ 𝒟'` relative to `W`: the right derived functor is defined at `X`, i.e. some cocone `c`
on the ind-object `X/W ⟶ 𝒟'`, `(s : X ⟶ X') ↦ F(X')` exhibits its vertex as a value `RF(X)`, and
the canonical map `F(X) ⟶ RF(X)` — the coprojection of `c` at the index `𝟙 X` — is an
isomorphism. -/
@[stacks 05SX, sga "4 XVII 1.2.1", sga "4 XVII 5.5.5"]
public abbrev ComputesRightDerived (F : D ⥤ D') (W : MorphismProperty D)
    [W.ContainsIdentities] (X : D) : Prop :=
  ∃ c, F.IsRightDerivedValueAt W X c ∧
    IsIso (c.ι.app (MorphismProperty.Under.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)))

/-- **Stacks 05SX(2)**. The object `X` of `𝒟` *computes* the left derived functor `LF` of
`F : 𝒟 ⥤ 𝒟'` relative to `W`: the left derived functor is defined at `X`, i.e. some cone `c` on
the pro-object `W/X ⟶ 𝒟'`, `(s : X' ⟶ X) ↦ F(X')` exhibits its vertex as a value `LF(X)`, and
the canonical map `LF(X) ⟶ F(X)` — the projection of `c` at the index `𝟙 X` — is an
isomorphism. -/
@[stacks 05SX, sga "4 XVII 5.5.5"]
public abbrev ComputesLeftDerived (F : D ⥤ D') (W : MorphismProperty D)
    [W.ContainsIdentities] (X : D) : Prop :=
  ∃ c, F.IsLeftDerivedValueAt W X c ∧
    IsIso (c.π.app (MorphismProperty.Over.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)))

end CategoryTheory.Functor

end

end

section

@[expose] public section

namespace CategoryTheory.MorphismProperty

open Limits

universe v₁ u₁

variable {D : Type u₁} [Category.{v₁} D] (W : MorphismProperty D)

/-- **Stacks 05Q0**, index category form: `X/W` is filtered when `W` has a left calculus of
fractions. A cocone on two objects is the Ore condition and a cocone on two parallel arrows is the
cancellation axiom. -/
@[sga "4 VI 6.5" "more general"]
theorem isFiltered_under_of_hasLeftCalculusOfFractions [W.HasLeftCalculusOfFractions] (X : D) :
    IsFiltered (W.Under ⊤ X) := by
  have : IsFilteredOrEmpty (W.Under ⊤ X) := by
    constructor
    · intro A B
      obtain ⟨q, hq⟩ := (RightFraction.mk A.hom A.prop B.hom).exists_leftFraction
      exact ⟨Under.mk ⊤ (B.hom ≫ q.s) (W.comp_mem _ _ B.prop q.hs),
        Under.homMk q.f hq.symm, Under.homMk q.s rfl, trivial⟩
    · intro A B a b
      obtain ⟨V, t, ht, hab⟩ := HasLeftCalculusOfFractions.ext a.right b.right A.hom A.prop
        (by rw [Under.w a, Under.w b])
      exact ⟨Under.mk ⊤ (B.hom ≫ t) (W.comp_mem _ _ B.prop ht), Under.homMk t rfl,
        Under.Hom.ext hab⟩
  exact { nonempty := ⟨Under.mk ⊤ (𝟙 X) (W.id_mem X)⟩ }

/-- If `W` has a left calculus of fractions, then `X/W` is filtered. -/
instance [W.HasLeftCalculusOfFractions] (X : D) : IsFiltered (W.Under ⊤ X) :=
  W.isFiltered_under_of_hasLeftCalculusOfFractions X

/-- `X/W` as Mathlib's `W.Under ⊤ X` maps to the full subcategory of `CategoryTheory.Under X`
(that is, of `StructuredArrow X (𝟭 D)`) on the arrows lying in `W`; see
`underEquivStructuredArrow`. -/
@[simps]
def underToStructuredArrow (X : D) :
    W.Under ⊤ X ⥤ ObjectProperty.FullSubcategory (fun f : CategoryTheory.Under X => W f.hom) where
  obj t := ⟨CategoryTheory.StructuredArrow.mk t.hom, t.prop⟩
  map f := ObjectProperty.homMk (CategoryTheory.StructuredArrow.homMk f.right (Under.w f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `underToStructuredArrow` is an equivalence of categories. -/
instance (X : D) : (W.underToStructuredArrow X).IsEquivalence where
  faithful := ⟨fun h => Under.Hom.ext (congrArg (fun g => g.hom.right) h)⟩
  full := ⟨fun f => ⟨Under.homMk f.hom.right (CategoryTheory.StructuredArrow.w f.hom), rfl⟩⟩
  essSurj := ⟨fun t => ⟨Under.mk ⊤ t.obj.hom t.property,
    ⟨ObjectProperty.isoMk _ (CategoryTheory.StructuredArrow.isoMk (Iso.refl _)
      (Category.comp_id _))⟩⟩⟩

/-- `X/W` as Mathlib's `W.Under ⊤ X` and as the full subcategory of `CategoryTheory.Under X`
(that is, of `StructuredArrow X (𝟭 D)`) on the arrows lying in `W` are equivalent. -/
noncomputable def underEquivStructuredArrow (X : D) :
    W.Under ⊤ X ≌ ObjectProperty.FullSubcategory (fun f : CategoryTheory.Under X => W f.hom) :=
  (W.underToStructuredArrow X).asEquivalence

section Diagrams

variable {X : D}

/-- The target of `MorphismProperty.Under.mk` (Mathlib records only its `hom` and `left`). -/
@[simp]
lemma Under.mk_right {A : D} (f : X ⟶ A) (hf : W f) : (Under.mk ⊤ f hf).right = A :=
  rfl

variable {D' : Type*} [Category D'] (F : D ⥤ D')

/-- The ind-object `(s : X ⟶ X') ↦ F(X')` of Tag 05S9 on objects. -/
@[simp high]
lemma Under.forget_comp_forget_comp_obj (t : W.Under ⊤ X) :
    (Under.forget W ⊤ X ⋙ CategoryTheory.Under.forget X ⋙ F).obj t = F.obj t.right :=
  rfl

/-- The ind-object `(s : X ⟶ X') ↦ F(X')` of Tag 05S9 on morphisms. -/
@[simp high]
lemma Under.forget_comp_forget_comp_map {s t : W.Under ⊤ X} (u : s ⟶ t) :
    (Under.forget W ⊤ X ⋙ CategoryTheory.Under.forget X ⋙ F).map u = F.map u.right :=
  rfl

/-- The pro-object `(s : X' ⟶ X) ↦ F(X')` of Tag 05S9 on objects. -/
@[simp high]
lemma Over.forget_comp_forget_comp_obj (t : W.Over ⊤ X) :
    (Over.forget W ⊤ X ⋙ CategoryTheory.Over.forget X ⋙ F).obj t = F.obj t.left :=
  rfl

/-- The pro-object `(s : X' ⟶ X) ↦ F(X')` of Tag 05S9 on morphisms. -/
@[simp high]
lemma Over.forget_comp_forget_comp_map {s t : W.Over ⊤ X} (u : s ⟶ t) :
    (Over.forget W ⊤ X ⋙ CategoryTheory.Over.forget X ⋙ F).map u = F.map u.left :=
  rfl

end Diagrams

end CategoryTheory.MorphismProperty

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']
  (F : D ⥤ D') (W : MorphismProperty D) (X : D)

/-- A value of `RF` at `X` is a cocone carrying an essential-constancy witness (Tag 05PU(1)). -/
theorem isRightDerivedValueAt_iff
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)) :
    F.IsRightDerivedValueAt W X c ↔ ∃ s₀ r, EssentiallyConstantInd.IsEssentiallyConstantWith
      (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F) c s₀ r :=
  ⟨fun ⟨s₀, r, h₁, h₂⟩ => ⟨s₀, r, h₁, fun s => (h₂ s).imp fun _ => exists_comm.1⟩,
    fun ⟨s₀, r, h⟩ => ⟨s₀, r, h.1, fun s => (h.2 s).imp fun _ => exists_comm.1⟩⟩

/-- `RF` is defined at `X` iff the ind-object `(s : X ⟶ X') ↦ F(X')` is essentially constant. -/
theorem exists_isRightDerivedValueAt_iff :
    (∃ c, F.IsRightDerivedValueAt W X c) ↔ EssentiallyConstantInd.IsEssentiallyConstantInd
      (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F) :=
  ⟨fun ⟨c, hc⟩ => ⟨c, (F.isRightDerivedValueAt_iff W X c).1 hc⟩,
    fun ⟨c, hc⟩ => ⟨c, (F.isRightDerivedValueAt_iff W X c).2 hc⟩⟩

/-- `X` computes `RF` iff some essentially constant cocone on the ind-object has an invertible
coprojection at the index `𝟙 X`. -/
theorem computesRightDerived_iff [W.ContainsIdentities] :
    F.ComputesRightDerived W X ↔
      ∃ c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F),
        (∃ s₀ r, EssentiallyConstantInd.IsEssentiallyConstantWith _ c s₀ r) ∧
          IsIso (c.ι.app (MorphismProperty.Under.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X))) :=
  exists_congr fun c => and_congr_left' (F.isRightDerivedValueAt_iff W X c)

variable {F W X}

/-- A value of `RF` at `X` is a colimit cocone of the ind-object. -/
noncomputable def IsRightDerivedValueAt.isColimit
    {c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
    (h : F.IsRightDerivedValueAt W X c) : IsColimit c :=
  ((F.isRightDerivedValueAt_iff W X c).1 h).choose_spec.choose_spec.isColimit

end CategoryTheory.Functor

end

end

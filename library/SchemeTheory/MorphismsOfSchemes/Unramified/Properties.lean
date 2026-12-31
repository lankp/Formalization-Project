/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Properties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Unramified.LocalStructure
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs
public import SchemeTheory.MorphismsOfSchemes.Unramified.Local
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Properties of unramified morphisms

## Main results

* `AlgebraicGeometry.unramified_iff_locallyOfFiniteType_and_formallyUnramified`,
  `AlgebraicGeometry.gUnramified_iff_locallyOfFinitePresentation_and_formallyUnramified`: a morphism
  is unramified if and only if it is locally of finite type and formally unramified, and
  G-unramified if and only if it is locally of finite presentation and formally unramified.
* `AlgebraicGeometry.unramified_isStableUnderComposition`,
  `AlgebraicGeometry.gUnramified_isStableUnderComposition`: compositions.
* `AlgebraicGeometry.unramified_isStableUnderBaseChange`,
  `AlgebraicGeometry.gUnramified_isStableUnderBaseChange`: base change.
* `AlgebraicGeometry.unramified_of_comp`: the first factor of an unramified composition is
  unramified.
* `AlgebraicGeometry.locallyQuasiFinite_of_unramified`: an unramified morphism is locally
  quasi-finite.
* `AlgebraicGeometry.finite_residueField_of_unramified`,
  `AlgebraicGeometry.isSeparable_residueField_of_unramified`: its residue field extensions are
  finite and separable.

## References

* [Stacks Project, Tag 02HE](https://stacks.math.columbia.edu/tag/02HE)
* [Stacks Project, Tag 02G9](https://stacks.math.columbia.edu/tag/02G9)
* [Stacks Project, Tag 02GA](https://stacks.math.columbia.edu/tag/02GA)
* [Stacks Project, Tag 02GG](https://stacks.math.columbia.edu/tag/02GG)
* [Stacks Project, Tag 02G8](https://stacks.math.columbia.edu/tag/02G8)
* [Stacks Project, Tag 02V5](https://stacks.math.columbia.edu/tag/02V5)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- An unramified morphism is locally of finite type. -/
@[stacks 02V5 "local finite-type part of the global consequence"]
public instance locallyOfFiniteType_of_unramified (f : X ⟶ S) [Unramified f] :
    LocallyOfFiniteType f := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
    (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finiteType_holdsForLocalizationAway).left]
  intro x
  obtain ⟨U, hU, hx, V, hV, e, h⟩ := Unramified.unramifiedAt (f := f) x
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hx, e, Algebra.Unramified.finiteType⟩

/-- An unramified morphism is formally unramified. -/
public lemma formallyUnramified_of_unramified (f : X ⟶ S) [Unramified f] :
    FormallyUnramified f := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @FormallyUnramified)
    (RingHom.FormallyUnramified.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.FormallyUnramified.holdsForLocalizationAway).left]
  intro x
  obtain ⟨U, hU, hx, V, hV, e, h⟩ := Unramified.unramifiedAt (f := f) x
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hx, e, Algebra.Unramified.formallyUnramified⟩

/-- **Stacks 02V5.** An unramified morphism is locally quasi-finite. -/
@[stacks 02V5 "fiber-isolation part of the global consequence", ega "IV 17.4.3"]
public instance locallyQuasiFinite_of_unramified (f : X ⟶ S) [Unramified f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyQuasiFinite)
    (RingHom.QuasiFinite.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.QuasiFinite.holdsForLocalizationAway).left]
  intro x
  obtain ⟨U, hU, hx, V, hV, e, h⟩ := Unramified.unramifiedAt (f := f) x
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  let : Algebra.Unramified Γ(S, V) Γ(X, U) := h
  exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hx, e,
    RingHom.quasiFinite_algebraMap.mpr (inferInstance : Algebra.QuasiFinite _ _)⟩

/-- An algebra is unramified if and only if its structure map is of finite type and formally
unramified. -/
private lemma algebraUnramified_iff_ringHom {R T : Type u} [CommRing R] [CommRing T]
    (g : R →+* T) :
    letI : Algebra R T := g.toAlgebra
    Algebra.Unramified R T ↔ (g.FiniteType ∧ g.FormallyUnramified) := by
  let : Algebra R T := g.toAlgebra
  change Algebra.Unramified R T ↔
    (RingHom.FiniteType (algebraMap R T) ∧ RingHom.FormallyUnramified (algebraMap R T))
  rw [RingHom.finiteType_algebraMap, RingHom.formallyUnramified_algebraMap]
  exact ⟨fun h => ⟨h.finiteType, h.formallyUnramified⟩, fun h => ⟨h.2, h.1⟩⟩

/-- An algebra is G-unramified if and only if its structure map is of finite presentation and
formally unramified. -/
private lemma algebraGUnramified_iff_ringHom {R T : Type u} [CommRing R] [CommRing T]
    (g : R →+* T) :
    letI : Algebra R T := g.toAlgebra
    Algebra.GUnramified R T ↔ (g.FinitePresentation ∧ g.FormallyUnramified) := by
  let : Algebra R T := g.toAlgebra
  change Algebra.GUnramified R T ↔
    (RingHom.FinitePresentation (algebraMap R T) ∧ RingHom.FormallyUnramified (algebraMap R T))
  rw [RingHom.finitePresentation_algebraMap, RingHom.formallyUnramified_algebraMap]
  exact ⟨fun h => ⟨h.finitePresentation, h.formallyUnramified⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Let `A` be the conjunction of a property `B` of ring maps and formal unramifiedness. The ring
maps of `f` on affine opens all have `A` if and only if they all have `B` and are all formally
unramified. -/
private lemma forall_appLE_iff_and
    {A B : ∀ {R T : Type u} [CommRing R] [CommRing T], (R →+* T) → Prop}
    (h : ∀ {R T : Type u} [CommRing R] [CommRing T] (g : R →+* T),
      A g ↔ (B g ∧ g.FormallyUnramified))
    (f : X ⟶ S) :
    (∀ (U : X.Opens), IsAffineOpen U → ∀ (V : S.Opens), IsAffineOpen V → ∀ (e : U ≤ f ⁻¹ᵁ V),
      A (f.appLE V U e).hom) ↔
    ((∀ {V : S.Opens}, IsAffineOpen V → ∀ {U : X.Opens}, IsAffineOpen U → ∀ (e : U ≤ f ⁻¹ᵁ V),
      B (f.appLE V U e).hom) ∧
    (∀ {V : S.Opens}, IsAffineOpen V → ∀ {U : X.Opens}, IsAffineOpen U → ∀ (e : U ≤ f ⁻¹ᵁ V),
      (f.appLE V U e).hom.FormallyUnramified)) := by
  refine ⟨fun H => ⟨fun {V} hV {U} hU e => ((h _).mp (H U hU V hV e)).1,
    fun {V} hV {U} hU e => ((h _).mp (H U hU V hV e)).2⟩, ?_⟩
  rintro ⟨hB, hform⟩ U hU V hV e
  exact (h _).mpr ⟨hB hV hU e, hform hV hU e⟩

/-- **Stacks 02HE, unramified morphisms.** A morphism is unramified if and only if it is locally of
finite type and formally unramified. -/
@[stacks 02HE "unramified case",
  ega "IV 17.4.1.2" "a) formally unramified"]
public theorem unramified_iff_locallyOfFiniteType_and_formallyUnramified (f : X ⟶ S) :
    Unramified f ↔ (LocallyOfFiniteType f ∧ FormallyUnramified f) := by
  refine ((unramified_tfae f).out 1 2).trans ?_
  rw [locallyOfFiniteType_iff, formallyUnramified_iff]
  exact forall_appLE_iff_and algebraUnramified_iff_ringHom f

/-- **Stacks 02HE, G-unramified morphisms.** A morphism is G-unramified if and only if it is locally
of finite presentation and formally unramified. -/
@[stacks 02HE "G-unramified case",
  ega "IV 17.3.2" "(ii) unramified",
  ega "IV 17.4.2" "a) ⇔ e)",
  ega "IV 17.4.1" "a) <=> e)", ega "IV 17.3.1" "unramified (net)"]
public theorem gUnramified_iff_locallyOfFinitePresentation_and_formallyUnramified (f : X ⟶ S) :
    GUnramified f ↔ (LocallyOfFinitePresentation f ∧ FormallyUnramified f) := by
  refine ((gUnramified_tfae f).out 1 2).trans ?_
  rw [locallyOfFinitePresentation_iff, formallyUnramified_iff]
  exact forall_appLE_iff_and algebraGUnramified_iff_ringHom f

/-- **Stacks 02G9, unramified morphisms.** A composition of unramified morphisms is unramified. -/
@[stacks 02G9 "unramified", sga "1 I 3.5" "more general",
  stacks 02WG "unramified"]
public instance unramified_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Unramified.{u}) :=
  HasRingHomProperty.stableUnderComposition
    (RingHom.FormallyUnramified.stableUnderComposition.and
      RingHom.finiteType_stableUnderComposition)

/-- **Stacks 02G9, G-unramified morphisms.** A composition of G-unramified morphisms is
G-unramified. -/
@[stacks 02G9 "G-unramified", ega "IV 17.3.3" "(ii)",
  stacks 02WG "unramified"]
public instance gUnramified_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@GUnramified.{u}) :=
  HasRingHomProperty.stableUnderComposition
    (RingHom.FormallyUnramified.stableUnderComposition.and
      RingHom.finitePresentation_stableUnderComposition)

/-- **Stacks 02GA, unramified morphisms.** A base change of an unramified morphism is unramified. -/
@[stacks 02GA "unramified", sga "1 I 3.5" "(iii)",
  stacks 02WF "unramified"]
public instance unramified_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun {X S : Scheme.{u}} (f : X ⟶ S) ↦ Unramified f) :=
  HasRingHomProperty.isStableUnderBaseChange
    (RingHom.FormallyUnramified.isStableUnderBaseChange.and
      RingHom.finiteType_isStableUnderBaseChange)

/-- **Stacks 02GA, G-unramified morphisms.** A base change of a G-unramified morphism is
G-unramified. -/
@[stacks 02GA "G-unramified",
  stacks 02WF "g unramified"]
public instance gUnramified_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun {X S : Scheme.{u}} (f : X ⟶ S) ↦ GUnramified f) :=
  HasRingHomProperty.isStableUnderBaseChange
    (RingHom.FormallyUnramified.isStableUnderBaseChange.and
      RingHom.finitePresentation_isStableUnderBaseChange)

/-- **Stacks 02GG (1).** If the composite `X ⟶ Y ⟶ S` is unramified, so is `X ⟶ Y`. -/
@[stacks 02GG "part (1)", sga "1 I 3.6" "(v)"]
public theorem unramified_of_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [Unramified (f ≫ g)] : Unramified f := by
  apply (unramified_iff_locallyOfFiniteType_and_formallyUnramified f).mpr
  have h := (unramified_iff_locallyOfFiniteType_and_formallyUnramified
    (f ≫ g)).mp (inferInstance : Unramified (f ≫ g))
  let := h.1
  let := h.2
  exact ⟨locallyOfFiniteType_of_comp f g, FormallyUnramified.of_comp f g⟩

/-- **Stacks 02G8, finiteness.** The residue field extensions of an unramified morphism are finite.
-/
@[stacks 02G8 "finite_separable_residue",
  ega "IV 17.4.1" "a) => d'' finiteness",
  sga "3 XI 1.3" "(ii) k(B)/k(A) finite", sga "1 I 3.1" "(ii)=>(i) finiteness"]
public instance finite_residueField_of_unramified (f : X ⟶ S) [Unramified f] (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (S.residueField (f x)) (X.residueField x) := by
  let : FormallyUnramified f := formallyUnramified_of_unramified f
  algebraize [(f.stalkMap x).hom]
  have : IsLocalHom (algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
  suffices h : Module.Finite
      (IsLocalRing.ResidueField <| S.presheaf.stalk (f x))
      (IsLocalRing.ResidueField <| X.presheaf.stalk x) by
    convert! h
    exact congrArg (fun A : Algebra (S.residueField (f x)) (X.residueField x) ↦
      @Algebra.toModule _ _ _ _ A) (Algebra.algebra_ext _ _ fun
        y : S.residueField (f x) ↦ by
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
      rfl)
  have : Algebra.EssFiniteType (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    RingHom.essFiniteType_algebraMap.mpr (LocallyOfFiniteType.stalkMap f x)
  have : Algebra.FormallyUnramified (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    RingHom.formallyUnramified_algebraMap.mpr (AlgebraicGeometry.FormallyUnramified.stalkMap f x)
  infer_instance

/-- **Stacks 02G8, separability.** The residue field extensions of an unramified morphism are
separable. -/
@[stacks 02G8 "finite_separable_residue",
  ega "IV 17.4.1" "a) => d'' separability",
  sga "3 XI 1.3" "(ii) k(B)/k(A) separable", sga "1 I 3.1" "(ii)=>(i) separability"]
public instance isSeparable_residueField_of_unramified (f : X ⟶ S) [Unramified f] (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Algebra.IsSeparable (S.residueField (f x)) (X.residueField x) := by
  let : FormallyUnramified f := formallyUnramified_of_unramified f
  infer_instance

end AlgebraicGeometry

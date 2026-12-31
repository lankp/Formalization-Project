/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings and proofs. It was changed by Pat
Lank in 2026.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Big fppf sites

A big fppf site is the category of the schemes below a cardinal with a set of fppf coverings that
represents every fppf covering up to combinatorial equivalence.  The big fppf site of a scheme `S`
in it is the slice over `S`; the big affine fppf site is the full subcategory of the affine schemes
over `S`, with the standard fppf coverings.

## Main definitions

* `AlgebraicGeometry.IsStandardFppfCovering`: a finite family of flat, finitely presented morphisms
  of affine schemes that covers the target
* `AlgebraicGeometry.BigFppfSite`, with `IsCovering` for its covering families and `topology` for
  the topology that they generate
* `AlgebraicGeometry.BigFppfOver`: the big fppf site of `S`
* `AlgebraicGeometry.BigAffineFppf`: the big affine fppf site of `S`

## Main results

* `AlgebraicGeometry.BigFppfSite.isSite`: the covering families satisfy the axioms of a site.
* `AlgebraicGeometry.BigFppfSite.residueField_spec_contains`: the site contains the spectra of the
  residue fields of its schemes.

## Implementation notes

The objects of `AlgebraicGeometry.BigFppfSite` form an essentially small class, not a set as in
[Stacks Project, Tag 021R].

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 021Q](https://stacks.math.columbia.edu/tag/021Q)
* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
-/

@[expose] public section

open Cardinal CategoryTheory

universe u v

namespace AlgebraicGeometry

/-! ### Standard fppf coverings -/

/-- A family `fᵢ : Uᵢ ⟶ T` is a **standard fppf covering** if it is finite, its
source and target schemes are affine, every `fᵢ` is flat and of finite presentation,
and the images of the `fᵢ` cover `T`. -/
@[stacks 021Q]
structure IsStandardFppfCovering {T : Scheme.{u}} {I : Type v}
    (U : I → Scheme.{u}) (f : ∀ i, U i ⟶ T) : Prop where
  /-- The family has finitely many members. -/
  finite_index : Finite I
  /-- The target of the covering is affine. -/
  affine_target : IsAffine T
  /-- Every source scheme in the covering is affine. -/
  affine_source : ∀ i, IsAffine (U i)
  /-- Every morphism in the covering is flat. -/
  flat : ∀ i, Flat (f i)
  /-- Every morphism in the covering is of finite presentation. -/
  finite_presentation : ∀ i, FinitePresentation (f i)
  /-- The images of the morphisms cover the target. -/
  jointly_surjective : (⋃ i, Set.range (f i)) = Set.univ

/-! ### Big fppf sites -/

/-- An indexed family in `Sch_κ` is fppf covering when its image in schemes belongs to
Mathlib's fppf precoverage. -/
def IsFppfCovering {κ : Cardinal.{u}} (E : Covering.{u + 1, u, u + 1} (SchemeBelow κ)) : Prop :=
  E.2.presieve₀ ∈ Scheme.fppfPrecoverage.comap (schemeBelowInclusion κ) E.1

/-- A covering of `Sch_κ` is supported on `S₀` when its target and all its source schemes
belong to `S₀`. -/
def CoveringSupportedOn {κ : Cardinal.{u}} (S₀ : Set Scheme.{u})
    (E : Covering.{u + 1, u, u + 1} (SchemeBelow κ)) : Prop :=
  E.1.1 ∈ S₀ ∧ ∀ i, (E.2.X i).1 ∈ S₀

/-- A big fppf site: a cardinal that bounds the schemes, a set of fppf coverings of these schemes,
and the prescribed sets of schemes and coverings that they contain. -/
@[stacks 021R "a size-bounded variant, equivalent by stacksBigFppfSiteEquivalence"]
structure BigFppfSite where
  /-- The initially prescribed set of schemes. -/
  initialSchemes : Set Scheme.{u}
  /-- The initial collection of schemes is set-sized in the working universe. -/
  initialSchemes_small : Small.{u} initialSchemes
  /-- The cardinal defining the full subcategory `Sch_κ`. -/
  cutoff : Cardinal.{u}
  /-- The cutoff `κ` is a strong limit cardinal of uncountable cofinality, and a countable diagram
  of schemes of size below `κ` has the same limits and colimits among these as among all schemes
  ([Stacks Project, Tag 000J]). -/
  isBigSchemeCutoff : IsBigSchemeCutoff cutoff
  /-- Every initially prescribed scheme belongs to `Sch_κ`. -/
  initialSchemes_mem : ∀ X ∈ initialSchemes, X.size < cutoff
  /-- The initially prescribed fppf covering families, regarded in `Sch_κ`. -/
  initialCoverings : Set (Covering (SchemeBelow cutoff))
  /-- The initial collection of coverings is set-sized. -/
  initialCoverings_small : Small.{u + 1} initialCoverings
  /-- Every object occurring in an initial covering belongs to the initial set of
  schemes. -/
  initialCoverings_supported :
    ∀ E ∈ initialCoverings, CoveringSupportedOn initialSchemes E
  /-- The cardinal bounding the index types of the chosen covering families. -/
  coveringBound : Cardinal.{u + 1}
  /-- A limit ordinal, as in [Stacks Project, Tag 000X]. No other field depends on it. -/
  coveringOrdinal : Ordinal.{u + 1}
  /-- The chosen ordinal is a limit ordinal. -/
  coveringOrdinal_isSuccLimit : Order.IsSuccLimit coveringOrdinal
  /-- Every initial covering belongs to the chosen bounded fppf system. -/
  initialCoverings_mem : ∀ E ∈ initialCoverings,
    CovBounded (IsFppfCovering (κ := cutoff)) coveringBound E
  /-- The chosen bounded fppf covering families satisfy the site axioms. -/
  coverings_isSite : IsSite (CovBounded (IsFppfCovering (κ := cutoff)) coveringBound)
  /-- Every fppf covering is combinatorially equivalent to a chosen bounded one. -/
  fppf_has_representative : ∀ E : Covering (SchemeBelow cutoff), IsFppfCovering E →
    ∃ E' : Covering (SchemeBelow cutoff),
      CovBounded (IsFppfCovering (κ := cutoff)) coveringBound E' ∧ Covering.CombEquiv E E'

namespace BigFppfSite

/-- The cutoff of a big fppf site is uncountable. -/
theorem aleph0_lt_cutoff (B : BigFppfSite.{u}) : ℵ₀ < B.cutoff :=
  B.isBigSchemeCutoff.aleph0_lt

/-- The cutoff of a big fppf site is a strong prelimit cardinal, hence is closed under the size
bounds used in the construction of schemes. -/
theorem cutoff_isStrongPrelimit (B : BigFppfSite.{u}) : Cardinal.IsStrongPrelimit B.cutoff :=
  B.isBigSchemeCutoff.isStrongPrelimit

/-- The cutoff of a big fppf site has uncountable cofinality. -/
theorem aleph0_lt_cutoff_cof (B : BigFppfSite.{u}) : ℵ₀ < B.cutoff.ord.cof :=
  B.isBigSchemeCutoff.aleph0_lt_cof

/-- The initial set of schemes of a big fppf site is small. -/
instance (B : BigFppfSite.{u}) : Small.{u} B.initialSchemes := B.initialSchemes_small

/-- The underlying category `Sch_κ` of a big fppf site. -/
abbrev Schemes (B : BigFppfSite.{u}) := SchemeBelow B.cutoff

/-- The canonical functor from a big fppf site's underlying category to all schemes. -/
abbrev inclusion (B : BigFppfSite.{u}) : B.Schemes ⥤ Scheme.{u} :=
  schemeBelowInclusion B.cutoff

/-- The canonical inclusion of a big fppf site is full. -/
instance (B : BigFppfSite.{u}) : B.inclusion.Full :=
  ObjectProperty.full_ι (schemeSizeBelow B.cutoff)

/-- The canonical inclusion of a big fppf site is faithful. -/
instance (B : BigFppfSite.{u}) : B.inclusion.Faithful :=
  ObjectProperty.faithful_ι (schemeSizeBelow B.cutoff)

/-- The selected covering families of a big fppf site. -/
def IsCovering (B : BigFppfSite.{u}) (E : Covering B.Schemes) : Prop :=
  CovBounded (IsFppfCovering (κ := B.cutoff)) B.coveringBound E

/-- A selected covering family is fppf. -/
lemma isFppfCovering_of_isCovering (B : BigFppfSite.{u}) {E : Covering B.Schemes}
    (hE : B.IsCovering E) : IsFppfCovering E := hE.1

/-- The selected covering families satisfy the site axioms. -/
lemma isSite (B : BigFppfSite.{u}) : IsSite B.IsCovering := B.coverings_isSite

/-- The precoverage whose covering presieves are represented by the selected covering
families. -/
def precoverage (B : BigFppfSite.{u}) : Precoverage B.Schemes where
  coverings X := {R | ∃ E : PreZeroHypercover.{u + 1} X, R = E.presieve₀ ∧
    B.IsCovering ⟨X, E⟩}

/-- The Grothendieck topology generated by the selected fppf covering families. -/
abbrev topology (B : BigFppfSite.{u}) : GrothendieckTopology B.Schemes :=
  B.precoverage.toGrothendieck

/-- A scheme is contained in a big fppf site precisely when it satisfies the site's size
cutoff. -/
abbrev Contains (B : BigFppfSite.{u}) (X : Scheme.{u}) : Prop := X.size < B.cutoff

/-- The spectrum of a residue field of a scheme contained in a big fppf site is contained in
it. -/
theorem residueField_spec_contains (B : BigFppfSite.{u})
    {X : Scheme.{u}} (hX : B.Contains X) (x : X) :
    B.Contains (Spec (.of (X.residueField x))) :=
  lt_of_le_of_lt
    (Scheme.size_le_of_mono_quasiCompact (X.fromSpecResidueField x)) hX

/-- Regard a scheme contained in a big fppf site as an object of its underlying
category. -/
@[implicit_reducible]
def obj (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X) : B.Schemes := ⟨X, hX⟩

end BigFppfSite

add_to_stacks 021R AlgebraicGeometry.SchemeBelow
add_to_stacks 021R AlgebraicGeometry.schemeBelowInclusion

/-! ### The big and big affine fppf sites of a scheme -/

section Over

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The big fppf category over `S`: the slice of the chosen big fppf category over its
object `S`. -/
@[stacks 021S "part (1), category", sga "4 XVII 0.10" "big fppf site",
  stacks 03XB "big fppf category"]
abbrev BigFppfOver := Over (B.obj hS)

namespace BigFppfOver

/-- Forget the structure morphism to `S`. -/
abbrev forget : BigFppfOver B S hS ⥤ B.Schemes :=
  Over.forget (B.obj hS)

/-- The canonical functor from the big fppf category over `S` to schemes. -/
abbrev toScheme : BigFppfOver B S hS ⥤ Scheme.{u} :=
  forget B S hS ⋙ B.inclusion

/-- A family in the slice covers when its underlying family covers in the chosen big fppf
site. -/
@[stacks 021S "part (1), coverings", stacks 03XB "big fppf coverings"]
abbrev IsCovering (E : Covering (BigFppfOver B S hS)) : Prop :=
  B.IsCovering ⟨(forget B S hS).obj E.1, E.2.map (forget B S hS)⟩

/-- The canonical localization of the big fppf site's Grothendieck topology at `S`. -/
@[stacks 03XB "big fppf topology"]
abbrev topology : GrothendieckTopology (BigFppfOver B S hS) :=
  B.topology.over (B.obj hS)

/-- Presheaves on the big fppf category over `S` have fibre products.  Without this instance and
the next one the search exceeds its limit. -/
instance (priority := high) hasPullbacks_presheaf :
    Limits.HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

variable {B S hS} in
/-- Two morphisms of presheaves on the big fppf category over `S` with the same target have a fibre
product. -/
instance (priority := high) hasPullback_presheaf {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ H) (g : G ⟶ H) : Limits.HasPullback f g :=
  (hasPullbacks_presheaf B S hS).has_limit _

end BigFppfOver

/-- A scheme over `S` that belongs to the big fppf site, viewed as an object of the big fppf
category over `S`. -/
abbrev siteObject {T : Scheme.{u}} (hT : B.Contains T) (b : T ⟶ S) :
    BigFppfOver B S hS :=
  Over.mk (ObjectProperty.homMk b : B.obj hT ⟶ B.obj hS)

/-- The property of an object of the big fppf category over `S` that its underlying
scheme is affine. -/
abbrev IsAffineOver : ObjectProperty (BigFppfOver B S hS) :=
  fun X ↦ IsAffine ((BigFppfOver.toScheme B S hS).obj X)

/-- The big affine fppf category over `S`: the full subcategory of the big fppf category over
`S` on objects with affine underlying scheme. -/
@[stacks 021S "part (2), category"]
abbrev BigAffineFppf := (IsAffineOver B S hS).FullSubcategory

namespace BigAffineFppf

/-- The canonical full embedding into the big fppf category over `S`. -/
abbrev inclusion : BigAffineFppf B S hS ⥤ BigFppfOver B S hS :=
  (IsAffineOver B S hS).ι

/-- The canonical functor from the big affine fppf category over `S` to schemes. -/
abbrev toScheme : BigAffineFppf B S hS ⥤ Scheme.{u} :=
  inclusion B S hS ⋙ BigFppfOver.toScheme B S hS

/-- The underlying scheme of an object of the big affine fppf category is affine. -/
instance isAffine_toScheme_obj (X : BigAffineFppf B S hS) :
    IsAffine ((toScheme B S hS).obj X) := X.property

/-- An indexed family in the big affine fppf category is standard fppf when its
underlying family of scheme morphisms is standard fppf. -/
abbrev IsStandardFppfCovering (E : Covering (BigAffineFppf B S hS)) : Prop :=
  _root_.AlgebraicGeometry.IsStandardFppfCovering
    (fun i ↦ (toScheme B S hS).obj (E.2.X i))
    (fun i ↦ (toScheme B S hS).map (E.2.f i))

/-- A family in the big affine category covers exactly when it is a covering of the big fppf
site over `S` and is standard fppf. -/
@[stacks 021S "part (2), coverings"]
abbrev IsCovering (E : Covering (BigAffineFppf B S hS)) : Prop :=
  BigFppfOver.IsCovering B S hS
      ⟨(inclusion B S hS).obj E.1, E.2.map (inclusion B S hS)⟩ ∧
    IsStandardFppfCovering B S hS E

/-- The precoverage presented by standard fppf covering families in the big
affine category over `S`. -/
def precoverage : Precoverage (BigAffineFppf B S hS) where
  coverings X := {R | ∃ E : PreZeroHypercover.{u + 1} X,
    R = E.presieve₀ ∧ IsCovering B S hS ⟨X, E⟩}

/-- The topology generated by the standard fppf covering families of the big
affine category over `S`. -/
abbrev topology : GrothendieckTopology (BigAffineFppf B S hS) :=
  (precoverage B S hS).toGrothendieck

end BigAffineFppf

end Over

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineFppfFaithfullyFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Faithful flatness of the global functions along an fppf covering of affines

Descent along a covering of a site computes the sections of a sheaf of modules over the base from
the sections over the members of the covering together with the gluing data, and over affine
objects of an fppf site that computation is the Amitsur complex of a ring map.  The ring map is
the one the covering induces on global functions, and the Amitsur complex computes with it
because it is *faithfully flat*: that is the single ring-theoretic input the whole descent
argument rests on, and it is what this file supplies.

Two shapes of covering are treated, and the second is the one a covering family has.  For a
single covering morphism the ring map is the one it induces on global functions.  For a family,
no member need be surjective, so no member's ring map is faithfully flat on its own; what is
faithfully flat is the *product* of the rings of global functions on the members, and it is so
because the family is jointly surjective.  That product is what the separatedness half of the
sheaf condition for a family runs through.

The single-morphism input is produced in three forms, of increasing distance from the ring
theory.  For one morphism of affine schemes which is flat and surjective, the map of global
functions is a faithfully flat ring map; this is Mathlib's
`AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine` read in one
direction, packaged here together with the transport which turns it into the
`Module.FaithfullyFlat` instance an Amitsur complex is stated for.  For a one-element covering
family of the fppf precoverage of schemes, flatness and surjectivity are exactly what membership
unfolds to, so the same conclusion is available from the covering alone.  And for a standard fppf
covering of an affine scheme by finitely many affine schemes, the morphism out of the coproduct of
the family is a single flat surjective morphism of affine schemes, so the ring of functions on the
disjoint union of the family is faithfully flat over the ring of functions on the base.

The same statements are then given for a slice of the fppf site associated with a category fibred
in groupoids over a big fppf category of schemes, which is where a sheaf of modules whose sections
are to be computed lives.  There the ring of sections of the coefficient sheaf of rings at an
object *is* the ring of global functions on the underlying scheme, and the restriction map along a
morphism *is* the induced map of global functions, both definitionally; the second of those is
recorded as a named equation, since definitional equations are neither rewritable nor visible to
instance search.

## Main results

* `AlgebraicGeometry.faithfullyFlat_appTop_of_flat_of_surjective`: **the map of global functions
  along a flat surjective morphism of affine schemes is a faithfully flat ring map.**
* `AlgebraicGeometry.faithfullyFlat_pi_of_exists_comap_eq`: **a finite product of flat algebras is
  faithfully flat as soon as every prime of the base lies under a prime of one of the factors.**
* `AlgebraicGeometry.exists_comap_appTop_eq_of_iUnion_range_eq_univ`: every prime of the ring of
  global functions on an affine scheme lies under a prime of the ring of global functions on a
  member of a jointly surjective family of morphisms from affine schemes.
* `AlgebraicGeometry.faithfullyFlat_pi_gamma_of_iUnion_range_eq_univ` and
  `AlgebraicGeometry.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage`: **the product of the
  rings of global functions on the members of a finite fppf covering family of an affine scheme by
  affine schemes is faithfully flat over the ring of global functions on the target.**
* `AlgebraicGeometry.FibredSite.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage`: the same
  for a finite fppf covering family of affine objects of a slice of an associated fppf site, which
  is the form `AlgebraicGeometry.FibredSite.exists_finite_affine_fppf_ofArrows_le_over` produces.

## Implementation notes

The algebra structure relating the two rings of global functions is an instance *argument*
together with an equation identifying its `algebraMap` with the map of global functions, rather
than being built here.  A consumer arrives carrying its own algebra structure, and often a scalar
tower stated for it; a second structure minted here would not be the one the tower is stated for.
The equation is discharged by `rfl` whenever the consumer's structure is the induced one.

`AlgebraicGeometry.faithfullyFlat_of_ringEquiv_gamma` is the form for a consumer whose two
commutative rings are not literally the rings of global functions but are identified with them —
for the slices of an associated fppf site the identification is
`AlgebraicGeometry.FibredSite.sectionRingEquivGamma` and is the identity, but a statement should
not have to know that.

The index type of a standard fppf covering is required to be small relative to the universe of
the schemes, so that the coproduct of the family exists.  This is implied by the finiteness which
is part of being a standard fppf covering, but it has to be an instance argument of the statement:
the coproduct occurs in the statement itself, before the hypothesis is available.

Nothing here needs the structure functor of the fibred category to be fibred in groupoids, and
nothing needs the covering to be locally of finite presentation: faithful flatness of a map of
affine schemes is flatness and surjectivity alone, and finite presentation is carried along only
because membership in the fppf precoverage supplies it.

The index type of a covering family is free of the universe of the schemes throughout, so a
consumer indexing a family by something of its own is not obliged to lift it; and the two
universes of the fibred category are free of the universe of the schemes as well.  The exceptions
are the statements naming a ring identified with a ring of global functions, where the universe of
that ring is the universe of the schemes: the global functions on a scheme in `Scheme.{u}` live in
`Type u`, and a ring equivalence onto them forces its source there.  In
`AlgebraicGeometry.faithfullyFlat_pi_of_exists_comap_eq`, which names no scheme, the base ring,
the index type and the factors live at three independent universes.

## References

* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w' w v u

namespace AlgebraicGeometry

section OneMorphism

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The map of global functions along a flat surjective morphism of affine schemes is a
faithfully flat ring map.**  A morphism of affine schemes is flat and surjective exactly when the
induced ring map is faithfully flat, by
`AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine`; this is the direction
which turns geometry into ring theory. -/
theorem faithfullyFlat_appTop_of_flat_of_surjective [IsAffine X] [IsAffine Y] [Flat f]
    [Surjective f] : f.appTop.hom.FaithfullyFlat :=
  (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).1 ⟨inferInstance, inferInstance⟩

end OneMorphism

section FinitePi

/-- **A finite product of flat algebras is faithfully flat as soon as every prime of the base is
the image of a prime of one of the factors.**  A finite product of modules is their direct sum, so
flatness is inherited; and if a maximal ideal generated the whole product then it would generate
each factor, which the prime lying over it in that factor forbids.

This is the form faithful flatness takes for a covering *family*: no single member of a covering
need be surjective, so no single factor need be faithfully flat, and it is the family which
covers.  It reproves, for the `Module.FaithfullyFlat` conclusion, the file-local
`AlgebraicGeometry.faithfullyFlat_pi_of_prime_lifts` of
`library/SchemeTheory/Descent/Modules/FpqcLocallyProjective.lean`, which is `private`
and so unavailable here. -/
@[ega "IV 2.2.6" "special case", sga "3 VIB 11.9.1" "partial"]
theorem faithfullyFlat_pi_of_exists_comap_eq {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (Bi : ι → Type*) [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    (hflat : ∀ i, Module.Flat A (Bi i))
    (hlift : ∀ q : PrimeSpectrum A, ∃ i, ∃ r : PrimeSpectrum (Bi i),
      PrimeSpectrum.comap (algebraMap A (Bi i)) r = q) :
    Module.FaithfullyFlat A (∀ i, Bi i) := by
  classical
  have _ := Fintype.ofFinite ι
  have _ : ∀ i, Module.Flat A (Bi i) := hflat
  rw [Module.faithfullyFlat_iff]
  refine ⟨Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι Bi).symm, ?_⟩
  intro 𝔪 h𝔪 heq
  obtain ⟨i, r, hr⟩ := hlift ⟨𝔪, h𝔪.isPrime⟩
  have hsurj : Function.Surjective (LinearMap.proj i : (∀ j, Bi j) →ₗ[A] Bi i) :=
    fun b => ⟨Function.update 0 i b, by simp⟩
  have hproj : 𝔪 • (⊤ : Submodule A (Bi i)) = ⊤ := by
    have hp : Submodule.map (LinearMap.proj i : (∀ j, Bi j) →ₗ[A] Bi i)
        (𝔪 • (⊤ : Submodule A (∀ j, Bi j))) = 𝔪 • (⊤ : Submodule A (Bi i)) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hsurj]
    rw [heq, Submodule.map_top, LinearMap.range_eq_top.2 hsurj] at hp
    exact hp.symm
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hproj
  have hle : 𝔪.map (algebraMap A (Bi i)) ≤ r.asIdeal :=
    Ideal.map_le_iff_le_comap.2 (le_of_eq (congrArg PrimeSpectrum.asIdeal hr).symm)
  rw [hproj, top_le_iff] at hle
  exact r.isPrime.ne_top hle

/-- **Every prime of the ring of global functions on an affine scheme lies under a prime of the
ring of global functions on a member of a jointly surjective family of morphisms from affine
schemes.**  A prime of the ring of global functions is a point of the scheme, the identification
being `AlgebraicGeometry.Scheme.isoSpec`; joint surjectivity produces a point of a member above
it, and `AlgebraicGeometry.Scheme.isoSpec_hom_naturality` says that the prime it names is carried
to the given one by the induced map of global functions. -/
theorem exists_comap_appTop_eq_of_iUnion_range_eq_univ {Z : Scheme.{u}} [IsAffine Z] {ι : Type w}
    {Y : ι → Scheme.{u}} [∀ i, IsAffine (Y i)] (g : ∀ i, Y i ⟶ Z)
    (hsurj : (⋃ i, Set.range (g i)) = Set.univ) (q : PrimeSpectrum Γ(Z, ⊤)) :
    ∃ i, ∃ r : PrimeSpectrum Γ(Y i, ⊤), PrimeSpectrum.comap (g i).appTop.hom r = q := by
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hsurj ▸ Set.mem_univ (Z.isoSpec.inv q))
  refine ⟨i, (Y i).isoSpec.hom y, ?_⟩
  have hnat := congrArg (fun t : Y i ⟶ Spec Γ(Z, ⊤) => t y)
    (Scheme.isoSpec_hom_naturality (g i))
  simp only [Scheme.Hom.comp_apply] at hnat
  have hid : Z.isoSpec.hom (Z.isoSpec.inv q) = q := by
    change (Z.isoSpec.inv ≫ Z.isoSpec.hom) q = q
    rw [Z.isoSpec.inv_hom_id]
    rfl
  rw [show PrimeSpectrum.comap (g i).appTop.hom ((Y i).isoSpec.hom y) =
      Spec.map (g i).appTop ((Y i).isoSpec.hom y) from rfl, hnat, hy]
  exact hid

/-- **The product of the rings of global functions on the members of a finite jointly surjective
family of flat morphisms from affine schemes to an affine scheme is faithfully flat over the ring
of global functions on the target.**

This is the form of faithful flatness a covering *family* supplies, and it is what descent along
the family needs: no member of the family is surjective by itself, so no single ring of global
functions is faithfully flat over the base, and the separatedness argument runs through the
product, where a section restricting to zero on every member is zero.

Each factor is flat because its morphism is
(`AlgebraicGeometry.Scheme.Hom.flat_appTop`), and
`AlgebraicGeometry.exists_comap_appTop_eq_of_iUnion_range_eq_univ` discharges the hypothesis of
`AlgebraicGeometry.faithfullyFlat_pi_of_exists_comap_eq` from joint surjectivity.  As everywhere
here the algebra structures are the consumer's own, identified with the maps of global functions
by hypothesis. -/
theorem faithfullyFlat_pi_gamma_of_iUnion_range_eq_univ {Z : Scheme.{u}} [IsAffine Z]
    {ι : Type w} [Finite ι] {Y : ι → Scheme.{u}} [∀ i, IsAffine (Y i)] (g : ∀ i, Y i ⟶ Z)
    [∀ i, Flat (g i)] (hsurj : (⋃ i, Set.range (g i)) = Set.univ)
    [∀ i, Algebra Γ(Z, ⊤) Γ(Y i, ⊤)]
    (halg : ∀ i, algebraMap Γ(Z, ⊤) Γ(Y i, ⊤) = (g i).appTop.hom) :
    Module.FaithfullyFlat Γ(Z, ⊤) (∀ i, Γ(Y i, ⊤)) := by
  refine faithfullyFlat_pi_of_exists_comap_eq _ (fun i => ?_) (fun q => ?_)
  · rw [← RingHom.flat_algebraMap_iff, halg i]
    exact (g i).flat_appTop
  · obtain ⟨i, r, hr⟩ := exists_comap_appTop_eq_of_iUnion_range_eq_univ g hsurj q
    exact ⟨i, r, by rwa [halg i]⟩

/-- **The product of the rings of global functions on the members of a finite fppf covering family
of an affine scheme by affine schemes is faithfully flat over the ring of global functions on the
target.**  Membership in the fppf precoverage of schemes is flatness of every member together with
joint surjectivity (`AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff`), which is exactly
what `AlgebraicGeometry.faithfullyFlat_pi_gamma_of_iUnion_range_eq_univ` asks for. -/
theorem faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage {Z : Scheme.{u}} [IsAffine Z]
    {ι : Type w} [Finite ι] {Y : ι → Scheme.{u}} [∀ i, IsAffine (Y i)] (g : ∀ i, Y i ⟶ Z)
    (hg : Presieve.ofArrows Y g ∈ Scheme.fppfPrecoverage Z)
    [∀ i, Algebra Γ(Z, ⊤) Γ(Y i, ⊤)]
    (halg : ∀ i, algebraMap Γ(Z, ⊤) Γ(Y i, ⊤) = (g i).appTop.hom) :
    Module.FaithfullyFlat Γ(Z, ⊤) (∀ i, Γ(Y i, ⊤)) := by
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at hg
  have _ : ∀ i, Flat (g i) := fun i => (hg.2 i).1
  exact faithfullyFlat_pi_gamma_of_iUnion_range_eq_univ g
    (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 (hg.1 z)) halg

end FinitePi

end AlgebraicGeometry

end

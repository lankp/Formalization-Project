/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CommutativeAlgebra.EssFiniteType.TensorLocalization
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.Descent
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Preliminaries.CommutativeAlgebra.LocalCompleteIntersection.FlatAscent
public import Preliminaries.CommutativeAlgebra.RegularPresentation
public import SchemeTheory.AlgebraicCurves.NodeStalkCompleteIntersection
public import SchemeTheory.MorphismsOfSchemes.LocalCompleteIntersection.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.LocalCompleteIntersection
public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
public import SchemeTheory.Schemes.SectionsAlgebra

/-!
# Schemes that are local complete intersections

The results of [Lan26l, §2.4] on the two notions of local complete intersection for schemes:
`AlgebraicGeometry.Scheme.IsLocalCompleteIntersectionOver`, for a scheme over a field `k` whose
local rings are complete intersections over `k` (Stacks, Tag 00SD), and
`AlgebraicGeometry.Scheme.IsLocalCompleteIntersection`, for a locally Noetherian scheme whose
local rings are complete intersections (Stacks, Tag 09Q3).

## Main results

* `AlgebraicGeometry.Scheme.isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver`:
  for a scheme locally of finite type over a field the two notions agree (Stacks, Tag 09Q6).
* `AlgebraicGeometry.Scheme.exists_affineOpen_isGlobalCompleteIntersection`: a point whose
  local ring is a complete intersection over `k` has an affine open neighborhood that is a
  global complete intersection over `k` (Stacks, Tag 00SG).
* `AlgebraicGeometry.Scheme.exists_affineOpen_regularPresentation`: such a point has an affine
  open neighborhood `Spec (B/(f₁, …, f_c))` with `B` regular of finite type over `k` and
  `f₁, …, f_c` a regular sequence (Stacks, Tags 00SC and 061L).
* `AlgebraicGeometry.Scheme.isLocalCompleteIntersectionOver_iff_forall_isClosed`,
  `AlgebraicGeometry.Scheme.isLocalCompleteIntersection_iff_forall_isClosed`: both properties
  can be tested at closed points (Stacks, Tag 00SH).
* `AlgebraicGeometry.Scheme.isLocalCompleteIntersection_iff_syntomic`: over a field, a scheme
  locally of finite type is a local complete intersection if and only if its structure morphism
  is syntomic (Stacks, Tag 01UG).
* `AlgebraicGeometry.Scheme.isLocalCompleteIntersection_Spec_iff`: for a Noetherian ring `R`,
  `Spec R` is a local complete intersection if and only if `R` is a local complete intersection
  ring (Stacks, Tag 09Q3 (2)).

## Implementation notes

For a morphism `f : X ⟶ Spec (.of k)`, the rings `Γ(X, U)` and the local rings of `X` are
`k`-algebras through `f`: `AlgebraicGeometry.Scheme.sectionsAlgebra` and
`AlgebraicGeometry.Scheme.stalkAlgebra`.  These are not instances; statements name them.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.4.
* [Stacks Project, Tags 00SC, 00SD, 00SG, 00SH, 01UG, 02IL, 061L, 09Q3,
  09Q6](https://stacks.math.columbia.edu)
-/

@[expose] public section

open CategoryTheory LocalCompleteIntersection Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Complete intersection local rings -/

/-- A locally Noetherian scheme is a local complete intersection if and only if all its local
rings are complete intersections. -/
theorem isLocalCompleteIntersection_iff (X : Scheme.{u}) [IsLocallyNoetherian X] :
    X.IsLocalCompleteIntersection ↔
      ∀ x : X, IsCompleteIntersectionRing (X.presheaf.stalk x) :=
  Iff.rfl

/-- An open subscheme of a local complete intersection is a local complete intersection: an open
immersion induces isomorphisms on local rings. -/
theorem IsLocalCompleteIntersection.of_isOpenImmersion {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsOpenImmersion f]
    (hY : Y.IsLocalCompleteIntersection) : X.IsLocalCompleteIntersection := fun x ↦
  isCompleteIntersectionRing_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
    (hY (f x))

/-- The spectrum of a Noetherian ring `R` is a local complete intersection if and only if `R` is
a local complete intersection ring in the sense of Stacks, Tag 09Q3 (2): all its localizations at
primes are complete intersections. -/
theorem isLocalCompleteIntersection_Spec_iff (R : CommRingCat.{u}) [IsNoetherianRing R] :
    (Spec R).IsLocalCompleteIntersection ↔ IsLocalCompleteIntersectionRing R := by
  have key (x : Spec R) (p : PrimeSpectrum R) (hp : p = x) :
      IsCompleteIntersectionRing ((Spec R).presheaf.stalk x) ↔
        IsCompleteIntersectionRing (Localization.AtPrime p.asIdeal) := by
    let : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra (R := R) x
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) p.asIdeal := by
      subst hp
      exact StructureSheaf.IsLocalization.to_stalk (R := R) p
    exact ⟨isCompleteIntersectionRing_of_ringEquiv
        (IsLocalization.algEquiv p.asIdeal.primeCompl ((Spec R).presheaf.stalk x)
          (Localization.AtPrime p.asIdeal)).toRingEquiv,
      isCompleteIntersectionRing_of_ringEquiv
        (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
          ((Spec R).presheaf.stalk x)).toRingEquiv⟩
  refine ⟨fun h p _ ↦ (key _ ⟨p, inferInstance⟩ rfl).1 (h _), fun h x ↦ ?_⟩
  let p : PrimeSpectrum R := x
  exact (key x p rfl).2 (h p.asIdeal)

/-- A locally Noetherian scheme all of whose local rings are regular is a local complete
intersection: the empty sequence is regular (AxiomMath's
`LocalCompleteIntersection.isCompleteIntersectionRing_of_isRegularLocalRing`). -/
theorem IsLocalCompleteIntersection.of_isRegularLocalRing_stalk {X : Scheme.{u}}
    [IsLocallyNoetherian X] (h : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) :
    X.IsLocalCompleteIntersection := fun x ↦
  have := h x
  isCompleteIntersectionRing_of_isRegularLocalRing _

/-! ### Schemes over a field -/

section OverField

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The structure of `k`-algebra on the local ring at `x` of a scheme `X` over a field `k`, by the
map `stalkStructureMap` of AxiomMath's `IsLocalCompleteIntersectionOver`.  For a scheme over the
spectrum of any commutative ring AxiomMath has it as `DCAG.BaseAdicFiltration.stalkAlgebra`.  An
abbreviation, so that it unfolds when it is declared as an instance. -/
noncomputable abbrev stalkAlgebra (x : X) : Algebra k (X.presheaf.stalk x) :=
  (stalkStructureMap k f x).toAlgebra

/-- A scheme over a field `k` is a local complete intersection over `k` if and only if all its
local rings are complete intersections over `k`. -/
theorem isLocalCompleteIntersectionOver_iff :
    IsLocalCompleteIntersectionOver k f ↔
      ∀ x : X, letI := stalkAlgebra k f x; IsCompleteIntersection k (X.presheaf.stalk x) :=
  Iff.rfl

/-- For a scheme `X` locally of finite type over a field `k` and an affine open `U`, the
`k`-algebra `Γ(X, U)` is of finite type.  This is AxiomMath's
`Deformation.Examples.finiteType_sectionsAlgebra`, for its own structure of algebra; its module is
not imported because it brings many modules that nothing else here uses. -/
theorem finiteType_sections [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := sectionsAlgebra k f U
    Algebra.FiniteType k Γ(X, U) := by
  let := sectionsAlgebra k f U
  refine RingHom.finiteType_algebraMap.1 ?_
  rw [RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp]
  exact (f.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)

/-- The local ring of a `k`-scheme at a point of an open `U` is an algebra over `Γ(X, U)`,
compatibly with the structures of `k`-algebra. -/
theorem isScalarTower_sections_stalk {U : X.Opens} (x : U) :
    letI := sectionsAlgebra k f U
    letI := stalkAlgebra k f x.1
    letI := X.presheaf.algebra_section_stalk x
    IsScalarTower k Γ(X, U) (X.presheaf.stalk (x : X)) := by
  let := sectionsAlgebra k f U
  let := stalkAlgebra k f x.1
  let := X.presheaf.algebra_section_stalk x
  have h : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x.1 (by simp) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)) ≫ X.presheaf.germ U x.1 x.2 :=
    ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (X.presheaf.germ_res (homOfLE le_top) x.1 x.2))))).symm
  exact IsScalarTower.of_algebraMap_eq fun z ↦ congrArg (fun φ ↦ φ.hom z) h

/-- For an affine open `U` of a `k`-scheme and `g ∈ Γ(X, U)`, the sections on the basic open of
`g` are the localization of `Γ(X, U)` away from `g`, as `k`-algebras. -/
theorem nonempty_algEquiv_away_sections_basicOpen {U : X.Opens} (hU : IsAffineOpen U)
    (g : Γ(X, U)) :
    letI := sectionsAlgebra k f U
    letI := sectionsAlgebra k f (X.basicOpen g)
    Nonempty (Localization.Away g ≃ₐ[k] Γ(X, X.basicOpen g)) := by
  let := sectionsAlgebra k f U
  let := sectionsAlgebra k f (X.basicOpen g)
  let : Algebra Γ(X, U) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  have : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    isScalarTower_sectionsAlgebra k f (X.basicOpen_le g)
  exact ⟨(IsLocalization.algEquiv (.powers g) (Localization.Away g)
    Γ(X, X.basicOpen g)).restrictScalars k⟩

/-- A point of an affine open `U` lies in the basic open of `g ∈ Γ(X, U)` if `g` is not in the
prime ideal of the point. -/
theorem mem_basicOpen_of_notMem_primeIdealOf {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    {g : Γ(X, U)} (hg : g ∉ (hU.primeIdealOf x).asIdeal) : (x : X) ∈ X.basicOpen g := by
  rw [← hU.fromSpec_image_basicOpen]
  exact ⟨hU.primeIdealOf x, (PrimeSpectrum.mem_basicOpen g _).2 hg, hU.fromSpec_primeIdealOf x⟩

/-- **Stacks, Tag 00SG**, at a point of a scheme.  Let `U` be an affine open of a scheme locally
of finite type over a field `k` and `x` a point of `U`.  The local ring at `x` is a complete
intersection over `k` if and only if `Γ(X, U)_g` is a global complete intersection over `k` for
some `g` not in the prime ideal of `x`
(AxiomMath's `IsCompleteIntersection.localization_atPrime_tfae`). -/
theorem isCompleteIntersection_stalk_iff_exists_isGlobalCompleteIntersection_away
    [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    letI := sectionsAlgebra k f U
    letI := stalkAlgebra k f x.1
    IsCompleteIntersection k (X.presheaf.stalk (x : X)) ↔
      ∃ g ∉ (hU.primeIdealOf x).asIdeal,
        IsGlobalCompleteIntersection k (Localization.Away g) := by
  let := sectionsAlgebra k f U
  let := stalkAlgebra k f x.1
  let := X.presheaf.algebra_section_stalk x
  have := finiteType_sections k f hU
  have := isScalarTower_sections_stalk k f x
  have := hU.isLocalization_stalk x
  exact (IsCompleteIntersection.localization_atPrime_tfae.{u, u, u, u} k Γ(X, U)
    (hU.primeIdealOf x).asIdeal (X.presheaf.stalk (x : X))).out 1 3

/-- **Stacks, Tag 00SH**, at a point of a scheme.  Let `U` be an affine open of a scheme locally
of finite type over a field `k` such that `Γ(X, U)` is a local complete intersection over `k`.
Then the local ring at every point of `U` is a complete intersection over `k`
(AxiomMath's `IsLocalCompleteIntersection.tfae`). -/
theorem isCompleteIntersection_stalk_of_isLocalCompleteIntersection_sections
    [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U)
    (h : letI := sectionsAlgebra k f U; _root_.IsLocalCompleteIntersection k Γ(X, U)) (x : U) :
    letI := stalkAlgebra k f x.1
    IsCompleteIntersection k (X.presheaf.stalk (x : X)) := by
  let := sectionsAlgebra k f U
  let := stalkAlgebra k f x.1
  let := X.presheaf.algebra_section_stalk x
  have := finiteType_sections k f hU
  have := isScalarTower_sections_stalk k f x
  have := hU.isLocalization_stalk x
  have key := ((_root_.IsLocalCompleteIntersection.tfae k Γ(X, U)).out 1 2).1 h
  exact key (hU.primeIdealOf x).asIdeal (X.presheaf.stalk (x : X))

/-- **[Lan26l, §2.4]**.  A scheme locally of finite type over a field `k` is a local complete
intersection if and only if it is a local complete intersection over `k`.

Source statement: "In particular, $X$ is a local complete intersection if, and only if, it is a
local complete intersection over $k$. Indeed, by the prior discussion, these two notions of
complete intersection agree for each local ring of $X$."  The agreement at each local ring is
Stacks, Tag 09Q6 (1), AxiomMath's
`AlgebraicGeometry.isCompleteIntersection_stalk_iff_isCompleteIntersectionRing`. -/
theorem isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver [LocallyOfFiniteType f]
    [IsLocallyNoetherian X] :
    X.IsLocalCompleteIntersection ↔ IsLocalCompleteIntersectionOver k f :=
  forall_congr' fun x ↦ (isCompleteIntersection_stalk_iff_isCompleteIntersectionRing k f x).symm

/-- **[Lan26l, §2.4]**.  Let `X` be a scheme locally of finite type over a field `k` and `x` a
point whose local ring is a complete intersection over `k`.  Then `x` has an affine open
neighborhood `U` such that `Γ(X, U)` is a global complete intersection over `k`.

Source statement: "Suppose $x\in |X|$ is such that $\mathcal{O}_{X,x}$ is a complete
intersection over $k$. After choosing an affine open neighborhood of $x$, and shrinking if
necessary, [Tag 00SG] allows us to find an affine open neighborhood $U=\operatorname{Spec}(R)$
of $x$ such that $R$ is a global complete intersection over $k$." -/
theorem exists_affineOpen_isGlobalCompleteIntersection [LocallyOfFiniteType f] (x : X)
    (hx : letI := stalkAlgebra k f x; IsCompleteIntersection k (X.presheaf.stalk x)) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      letI := sectionsAlgebra k f U.1
      IsGlobalCompleteIntersection k Γ(X, U.1) := by
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.1 := by
    rw [← Opens.mem_iSup, iSup_affineOpens_eq_top]
    trivial
  obtain ⟨g, hg, hgci⟩ :=
    (isCompleteIntersection_stalk_iff_exists_isGlobalCompleteIntersection_away k f U.2
      ⟨x, hxU⟩).1 hx
  let := sectionsAlgebra k f U.1
  let := sectionsAlgebra k f (X.basicOpen g)
  obtain ⟨e⟩ := nonempty_algEquiv_away_sections_basicOpen k f U.2 g
  refine ⟨X.affineBasicOpen g, mem_basicOpen_of_notMem_primeIdealOf U.2 ⟨x, hxU⟩ hg, ?_⟩
  exact gci_transport k (B := Γ(X, X.basicOpen g)) e hgci

/-- **[Lan26l, §2.4]**, the neighborhoods of complete intersection points.  Let `X` be a scheme
locally of finite type over a field `k` and `x` a point whose local ring is a complete
intersection.  Then `x` has an affine open neighborhood `U` with a surjection `φ : B → Γ(X, U)`
of `k`-algebras from a regular `k`-algebra `B` of finite type, whose kernel is generated by a
regular sequence of `B`.

Source statement: "We can shrink $U$ further so that $R\cong B/(f_1,\ldots,f_c)$ where $B$ is a
regular finite type $k$-algebra and $f_1,\ldots,f_c$ is a regular sequence in $B$. […] Hence, if
needed, we replace $U$ by the principal open subset defined by the image of $g$ in $R$."  The
map `φ` is a map of `k`-algebras for the structure of `Γ(X, U)` induced by `f`. -/
theorem exists_affineOpen_regularPresentation [LocallyOfFiniteType f] [IsLocallyNoetherian X]
    (x : X) (hx : IsCompleteIntersectionRing (X.presheaf.stalk x)) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
        (_ : IsRegularRing B) (φ : B →+* Γ(X, U.1)) (fs : List B),
        φ.comp (algebraMap k B) =
            ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom ∧
          Function.Surjective φ ∧ RingTheory.Sequence.IsRegular B fs ∧
            Ideal.ofList fs = RingHom.ker φ := by
  obtain ⟨U, hxU, hU⟩ := exists_affineOpen_isGlobalCompleteIntersection k f x
    ((isCompleteIntersection_stalk_iff_isCompleteIntersectionRing k f x).2 hx)
  let := sectionsAlgebra k f U.1
  obtain ⟨g, hg, B, _, _, _, _, φ, fs, hφ, hfs, hker⟩ :=
    hU.exists_away_regularPresentation (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  let := sectionsAlgebra k f (X.basicOpen g)
  obtain ⟨e⟩ := nonempty_algEquiv_away_sections_basicOpen k f U.2 g
  refine ⟨X.affineBasicOpen g, mem_basicOpen_of_notMem_primeIdealOf U.2 ⟨x, hxU⟩ hg, B,
    inferInstance, inferInstance, inferInstance, inferInstance,
    (e.toAlgHom.comp φ).toRingHom, fs, RingHom.ext fun a ↦ (e.toAlgHom.comp φ).commutes a,
    e.surjective.comp hφ, hfs, ?_⟩
  rw [hker]
  ext b
  exact RingHom.mem_ker.trans (map_eq_zero_iff e e.injective).symm

/-- **[Lan26l, §2.4]** (Stacks, Tag 00SH, for schemes).  A scheme locally of finite type over a
field `k` is a local complete intersection over `k` if and only if its local rings at closed
points are complete intersections over `k`.

Source statement: "By [Tag 00SH], $X$ is a local complete intersection over $k$ if, and only if,
$\mathcal{O}_{X,x}$ is a complete intersection over $k$ for all closed points $x\in |X|$. […]
each closed point has an affine open neighborhood which is a global complete intersection over
$k$. In particular, all local rings of such a neighborhood are complete intersections over $k$
[Tag 00SH]. Since every point of the quasi-compact scheme $X$ specializes to a closed point,
such affine open neighborhoods cover $X$."  Specialization to a closed point is Stacks,
Tag 02IL, AxiomMath's `AlgebraicGeometry.exists_specializes_closedPoint`. -/
theorem isLocalCompleteIntersectionOver_iff_forall_isClosed [LocallyOfFiniteType f] :
    IsLocalCompleteIntersectionOver k f ↔
      ∀ x : X, IsClosed {x} →
        letI := stalkAlgebra k f x
        IsCompleteIntersection k (X.presheaf.stalk x) := by
  refine ⟨fun h x _ ↦ h x, fun h y ↦ ?_⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨x, hx, hyx⟩ := exists_specializes_closedPoint X y
  obtain ⟨U, hxU, hU⟩ :=
    exists_affineOpen_isGlobalCompleteIntersection k f x (h x (mem_closedPoints_iff.1 hx))
  let := sectionsAlgebra k f U.1
  exact isCompleteIntersection_stalk_of_isLocalCompleteIntersection_sections k f U.2
    hU.isLocalCompleteIntersection ⟨y, hyx.mem_open U.1.2 hxU⟩

/-- **[Lan26l, §2.4]**.  A scheme locally of finite type over a field is a local complete
intersection if and only if its local rings at closed points are complete intersections.

Source statement: "Moreover, if $\mathcal{O}_{X,x}$ is a complete intersection for every closed
point $x\in |X|$, then each closed point has an affine open neighborhood which is a global
complete intersection over $k$. […] such affine open neighborhoods cover $X$." -/
theorem isLocalCompleteIntersection_iff_forall_isClosed [LocallyOfFiniteType f]
    [IsLocallyNoetherian X] :
    X.IsLocalCompleteIntersection ↔
      ∀ x : X, IsClosed {x} → IsCompleteIntersectionRing (X.presheaf.stalk x) :=
  (isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver k f).trans
    ((isLocalCompleteIntersectionOver_iff_forall_isClosed k f).trans
      (forall_congr' fun x ↦ imp_congr_right fun _ ↦
        isCompleteIntersection_stalk_iff_isCompleteIntersectionRing k f x))

/-- A scheme locally of finite type over a field `k` is a local complete intersection if and
only if its structure morphism is syntomic (Stacks, Tag 01UC (3)): this is Stacks, Tag 01UG,
AxiomMath's `AlgebraicGeometry.localCompleteIntersection_tfae`. -/
theorem isLocalCompleteIntersection_iff_syntomic [LocallyOfFiniteType f]
    [IsLocallyNoetherian X] :
    X.IsLocalCompleteIntersection ↔ Syntomic f :=
  (isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver k f).trans
    ((localCompleteIntersection_tfae k X f).out 3 1)

end OverField

end AlgebraicGeometry.Scheme

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotientCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.FiniteFreeResidueExtension
public import Preliminaries.CommutativeAlgebra.Ideal.FinitePrimeAvoidance
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Integral
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.IdempotentRank
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.PolynomialBaseChange
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.TensorPushout
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpen
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpenRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionEquivalenceRelation
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Degree
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientFromPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientInvariantPreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientKernelPair
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.InvariantAffineCover
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.GroupoidRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.FiniteFlatQuotientAffine
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionQuotientImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet

/-!
# The quotient of a finite locally free groupoid with affine orbits

Let `(U, R, s, t, c)` be a groupoid scheme over `S` with `s` and `t` finite locally free and `(t,
s)` an equivalence relation, and suppose that `U` is covered by `R`-invariant affine opens. The
affine quotients of these opens are open charts of the fppf quotient sheaf `U/R`, so `U/R` is
represented by a scheme `M`. The morphism `U ⟶ M` is finite locally free and surjective with `R = U
×_M U`, so `M` represents `U/R` on every big fppf site (Stacks 07S6).

## Main results

* `AlgebraicGeometry.Space.exists_isOpenImmersion_chart_quotientSheaf_of_isInvariantOpen`: the chart
  of `U/R` at an `R`-invariant affine open.
* `AlgebraicGeometry.Space.isRepresentable_quotientSheaf_of_isInvariantOpen_isAffineOpen_cover`:
  `U/R` is representable.
* `AlgebraicGeometry.Space.exists_quotientMap_isRepresented_of_isInvariantOpen_isAffineOpen_cover`
  and `AlgebraicGeometry.Space.exists_quotientMap_isRepresented_of_affineOrbits`: the quotient
  scheme and the quotient morphism on one big fppf site.
* `AlgebraicGeometry.Space.nonempty_finiteFlatQuotient_of_affineOrbits`: a groupoid with affine
  orbits has a finite flat quotient.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 02WU](https://stacks.math.columbia.edu/tag/02WU)
* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 03JE](https://stacks.math.columbia.edu/tag/03JE)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Cardinal Opposite
open DCAG.Groupoids DCAG.Morphisms AlgebraicGeometry.GroupoidScheme

noncomputable section

universe u

namespace AlgebraicGeometry.Space

/-- An open immersion with image `U` is isomorphic to the inclusion of `U`. -/
private theorem exists_iso_hom_comp_ι_eq {X Z : Scheme.{u}} (f : Z ⟶ X)
    [AlgebraicGeometry.IsOpenImmersion f] (U : X.Opens) (hf : Set.range f.base = U) :
    ∃ α : Z ≅ U.toScheme, α.hom ≫ U.ι = f :=
  ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq f U.ι (by rw [hf, U.range_ι]),
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩

/-- If `t ≫ q = w` for an isomorphism `q` of presheaves of sets, then the inverse of `q` maps `w z`
to `t z`. -/
private theorem inv_app_apply_of_comp_eq {C : Type*} [Category* C] {A P Q : Cᵒᵖ ⥤ Type u}
    (q : A ⟶ P) [IsIso q] {t : Q ⟶ A} {w : Q ⟶ P} (h : t ≫ q = w) (T : Cᵒᵖ) (z : Q.obj T) :
    (inv q).app T (w.app T z) = t.app T z := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← h, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-- The quotient sheaf of an affine groupoid scheme with finite locally free source and target is
represented on a big fppf site by the affine quotient, compatibly with the projection. -/
private theorem exists_yoneda_iso_quotientSheaf_of_isAffine {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source]
    (B : BigFppfSite.{u}) (hS : B.Contains S) (hU : B.Contains G.objects.left) :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    ∃ (X : BigFppfOver B S hS) (p : G.objects ⟶ F.obj X)
      (e : yoneda.obj X ≅ (quotientSheaf J F (groupoidPreRelation G)).obj),
      ((BigFppfOver.toScheme B S hS).obj X).size ≤ G.objects.left.size ∧
      Surjective p.left ∧ IsFiniteLocallyFree p.left ∧
      ∀ (T : BigFppfOver B S hS) (z : F.obj T ⟶ G.objects) (b : T ⟶ X), F.map b = z ≫ p →
        e.hom.app (op T) b = (toQuotientSheaf J F (groupoidPreRelation G)).app (op T) z := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : F.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  have : F.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
  let X : BigFppfOver B S hS := Over.mk (X := B.obj hS) (Y := B.obj (contains_quotientOver G B hU))
    (ObjectProperty.homMk (quotientOver G).hom)
  obtain ⟨hM, q, hq, hfac⟩ := quotientSheaf_isRepresented G B hS
  have : IsIso q.hom := (sheafToPresheaf _ _).map_isIso q
  refine ⟨X, quotientProjection G, asIso (yonedaToPoints F X) ≪≫ (asIso q.hom).symm,
    size_quotientOver_le G, (surjective_iff _).2 (surjective_objectsToInvariantSpectrum G),
    AlgebraicGeometry.GroupoidScheme.isFiniteLocallyFree_objectsToInvariantSpectrum G, fun T z b
      hb ↦ ?_⟩
  exact (congrArg ((inv q.hom).app (op T)) hb).trans (inv_app_apply_of_comp_eq q.hom hfac (op T) z)

/-- The map of quotient sheaves from the restriction of a groupoid scheme `G` along `g : U' ⟶ U` to
`G` sends the class of a point `z` of `U'` to the class of `z ≫ g`. -/
private theorem restrictionQuotientMap_app_toQuotientSheaf {S : Scheme.{u}} {C : Type*}
    [Category.{u} C] (J : GrothendieckTopology C) [HasSheafify J (Type u)] (F : C ⥤ Over S)
    (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects) (H : Restriction G g) (T : C)
    (z : F.obj T ⟶ U') :
    (restrictionQuotientMap J F G g H).hom.app (op T)
        ((toQuotientSheaf J F (groupoidPreRelation H.groupoid)).app (op T)
          (z ≫ eqToHom H.objects_eq.symm)) =
      (toQuotientSheaf J F (groupoidPreRelation G)).app (op T) (z ≫ g) := by
  have h : (z ≫ eqToHom H.objects_eq.symm) ≫ H.hom.mapObjects = z ≫ g := by
    simp [H.mapObjects_eq]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (toQuotientSheaf_comp_quotientSheafMap J F (groupoidPreRelation H.groupoid)
      (groupoidPreRelation G) H.hom.mapArrows H.hom.mapObjects
      (by simpa [groupoidPreRelation, PreRelation.source] using H.hom.map_source)
      (by simpa [groupoidPreRelation, PreRelation.target] using H.hom.map_target)) (op T)) _).trans
    (congrArg (fun w ↦ (toQuotientSheaf J F (groupoidPreRelation G)).app (op T) w) h)

/-- The affine quotient of the restriction of a groupoid scheme to an invariant affine open
`g : Y ⟶ U` is an open chart of the quotient sheaf `U/R`. -/
private theorem exists_isOpenImmersion_chart_of_isAffine {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] (B : BigFppfSite.{u}) (hS : B.Contains S)
    (Y : BigFppfOver B S hS)
    (g : (Over.post B.inclusion : BigFppfOver B S hS ⥤ Over S).obj Y ⟶ G.objects)
    [AlgebraicGeometry.IsOpenImmersion g.left] [IsAffine ((BigFppfOver.toScheme B S hS).obj Y)]
    (hinv : ∀ r : G.arrows.left, G.source.left.base r ∈ Set.range g.left.base →
      G.target.left.base r ∈ Set.range g.left.base) :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    ∃ (X : BigFppfOver B S hS) (π : Y ⟶ X)
      (k : yoneda.obj X ⟶ (quotientSheaf J F (groupoidPreRelation G)).obj),
      IsOpenImmersion B S hS k ∧
      ((BigFppfOver.toScheme B S hS).obj X).size ≤ G.objects.left.size ∧
      Surjective ((BigFppfOver.toScheme B S hS).map π) ∧
      IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map π) ∧
      ∀ (T : BigFppfOver B S hS) (a : T ⟶ Y), k.app (op T) (a ≫ π) =
        (toQuotientSheaf J F (groupoidPreRelation G)).app (op T) (F.map a ≫ g) := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : F.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  have : F.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
  let J := BigFppfOver.topology B S hS
  let H := GroupoidScheme.restrict G g
  have hobj : H.groupoid.objects.left = (BigFppfOver.toScheme B S hS).obj Y :=
    congrArg Over.left H.objects_eq
  have : IsAffine (F.obj Y).left := ‹IsAffine ((BigFppfOver.toScheme B S hS).obj Y)›
  have : IsAffine H.groupoid.objects.left := by rwa [hobj]
  have := restriction_isAffine_arrows G g H hinv
  have := restriction_source_isFiniteLocallyFree G g H hinv
  have := restriction_target_isFiniteLocallyFree G g H hinv
  have := restriction_isEquivalenceRelation G g H
  obtain ⟨X, p, e, hsize, hsurj, hflf, he⟩ :=
    exists_yoneda_iso_quotientSheaf_of_isAffine H.groupoid B hS (hobj ▸ Y.left.property)
  let ε : F.obj Y ⟶ H.groupoid.objects := eqToHom H.objects_eq.symm
  have hπ : (BigFppfOver.toScheme B S hS).map (F.preimage (ε ≫ p)) = ε.left ≫ p.left :=
    congrArg Over.Hom.left (F.map_preimage (ε ≫ p))
  refine ⟨X, F.preimage (ε ≫ p), e.hom ≫ (restrictionQuotientMap J F G g H).hom, ?_,
    hsize.trans ((Scheme.size_congr (eqToIso hobj)).trans_le
      (Scheme.size_le_of_isOpenImmersion g.left)),
    hπ ▸ MorphismProperty.RespectsIso.precomp @Surjective ε.left _ hsurj,
    hπ ▸ MorphismProperty.RespectsIso.precomp @IsFiniteLocallyFree ε.left _ hflf, fun T a ↦ ?_⟩
  · rw [restrictionQuotientMap_factor]
    exact MorphismProperty.RespectsIso.precomp _
      (e ≪≫ (sheafToPresheaf J (Type u)).mapIso (groupoidRestrictionQuotientIso J F G g H)).hom _
      (isOpenImmersion_restrictedQuotientMap_of_groupoid G B hS g)
  · exact (congrArg (fun w ↦ (restrictionQuotientMap J F G g H).hom.app (op T) w)
      (he T (F.map a ≫ ε) _ (by rw [F.map_comp, F.map_preimage, Category.assoc]))).trans
        (restrictionQuotientMap_app_toQuotientSheaf J F G g H T (F.map a))

/-- Let `(U, R, s, t, c)` be a groupoid scheme over `S` with `s` and `t` finite locally free and
`(t, s)` an equivalence relation, and let `V` be an `R`-invariant affine open of `U`. There are an
open immersion `gS : Y ⟶ U` with image `V`, a surjective finite locally free morphism `π : Y ⟶ X` of
objects of the site, with `X` of size at most that of `U`, and an open immersion `k : X ⟶ U/R` such
that `k ∘ π` is the restriction of the projection `U ⟶ U/R` to `Y`. Every point of `U` with image in
`V` factors through `gS`. -/
theorem exists_isOpenImmersion_chart_quotientSheaf_of_isInvariantOpen {S : Scheme.{u}}
    (G : GroupoidScheme S) [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source]
    (B : BigFppfSite.{u}) (hS : B.Contains S) (hU : B.Contains G.objects.left)
    {V : G.objects.left.Opens} (hVinv : IsInvariantOpen G V) (hVaff : IsAffineOpen V) :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    ∃ (X Y : BigFppfOver B S hS) (π : Y ⟶ X) (gS : F.obj Y ⟶ G.objects)
      (k : yoneda.obj X ⟶ (quotientSheaf J F (groupoidPreRelation G)).obj),
      IsOpenImmersion B S hS k ∧
      ((BigFppfOver.toScheme B S hS).obj X).size ≤ G.objects.left.size ∧
      AlgebraicGeometry.IsOpenImmersion gS.left ∧
      Set.range gS.left.base = (V : Set G.objects.left) ∧
      Function.Surjective ((BigFppfOver.toScheme B S hS).map π).base ∧
      IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map π) ∧
      (∀ (T : BigFppfOver B S hS) (a : T ⟶ Y), k.app (op T) (a ≫ π) =
        (toQuotientSheaf J F (groupoidPreRelation G)).app (op T) (F.map a ≫ gS)) ∧
      (∀ (T : BigFppfOver B S hS) (h : F.obj T ⟶ G.objects),
        Set.range h.left.base ⊆ (V : Set G.objects.left) →
        ∃ a : T ⟶ Y, F.map a ≫ gS = h) := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : F.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  have : F.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
  let Uobj := siteObject B S hS hU G.objects.hom
  obtain ⟨Y, fY, hoi, hrange, hfac⟩ := exists_restrict_bigFppfOver Uobj V
  let g : F.obj Y ⟶ G.objects := F.map fY
  have : AlgebraicGeometry.IsOpenImmersion g.left := hoi
  have hgr : Set.range g.left.base = (V : Set G.objects.left) := hrange
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj Y) := by
    obtain ⟨e, -⟩ := exists_iso_hom_comp_ι_eq g.left V hgr
    have : IsAffine V.toScheme := hVaff
    exact IsAffine.of_isIso e.hom
  obtain ⟨X, π, k, hk, hsize, hsurj, hflf, hπ⟩ :=
    exists_isOpenImmersion_chart_of_isAffine G B hS Y g
      (forall_mem_range_of_isInvariantOpen G g hVinv hgr)
  refine ⟨X, Y, π, g, k, hk, hsize, hoi, hgr, hsurj.surj, hflf, hπ, fun T h hsub ↦ ?_⟩
  obtain ⟨h₀, rfl⟩ := F.map_surjective (X := T) (Y := Uobj) h
  obtain ⟨a, ha⟩ := hfac h₀ hsub
  exact ⟨a, (F.map_comp a fY).symm.trans (congrArg F.map ha)⟩

/-- Let `c : P ⟶ Q` and `k : P' ⟶ Q` be maps of presheaves. If the image under `c` of the value of a
field-valued point `p` of `P` is the image under `k` of a value on the same field, then the image of
the point of `p` lies in the image of `|P'|`. -/
private theorem pointsMap_class_mem_range {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {P P' Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (c : P ⟶ Q) (k : P' ⟶ Q)
    (p : FieldValuedPoint B S hS P) (b : P'.obj (op (FieldValuedPoint.siteObject B S hS P p)))
    (h : k.app _ b = c.app _ p.value) :
    pointsMap B S hS P c (p.class B S hS P) ∈ Set.range (pointsMap B S hS P' k) := by
  refine ⟨FieldValuedPoint.class B S hS P'
    { carrier := p.carrier, contained := p.contained, toBase := p.toBase, value := b }, ?_⟩
  exact FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS _
    ⟨_, FieldValuedPoint.dominates_refl B S hS _ _,
      ⟨𝟙 _, (ConcreteCategory.congr_hom (Q.map_id _) _).trans h.symm⟩⟩

/-- Let `(U, R, s, t, c)` be a groupoid scheme over `S` with `s` and `t` finite locally free and
`(t, s)` an equivalence relation. If `U` is covered by fewer `R`-invariant affine opens than the
cutoff of the site, then the fppf quotient sheaf `U/R` is representable. -/
@[stacks 07S6 "representability of the quotient sheaf",
  sga "3 V 4.1" "(iv), special case",
  sga "3 V 7.1" "(iv), special case"]
theorem isRepresentable_quotientSheaf_of_isInvariantOpen_isAffineOpen_cover {S : Scheme.{u}}
    (G : GroupoidScheme S) [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source]
    (B : BigFppfSite.{u}) (hS : B.Contains S) (hU : B.Contains G.objects.left)
    {ι : Type u} (hι : #ι < B.cutoff) (V : ι → G.objects.left.Opens)
    (hVinv : ∀ i, IsInvariantOpen G (V i)) (hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i, V i = ⊤) :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    (quotientSheaf J F (groupoidPreRelation G)).obj.IsRepresentable := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : F.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  have : F.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
  let J := BigFppfOver.topology B S hS
  let Uobj := siteObject B S hS hU G.objects.hom
  choose X Y π gS k hk hsize hgoi hgr hπsurj hπflf hπeq hfacY using fun i ↦
    exists_isOpenImmersion_chart_quotientSheaf_of_isInvariantOpen G B hS hU (hVinv i) (hVaff i)
  refine isRepresentable_of_isOpenImmersion_cover_of_chart B S hS
    (quotientSheaf J F (groupoidPreRelation G)).property hι hU hsize k hk
    (quotientChart J F Uobj (groupoidPreRelation G))
    (isLocallySurjective_quotientChart J F Uobj (groupoidPreRelation G)) ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  let T := FieldValuedPoint.siteObject B S hS (yoneda.obj Uobj) p
  let h : F.obj T ⟶ G.objects := F.map p.value
  have : Subsingleton (F.obj T).left :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier)))
  let z : (F.obj T).left := (default : Spec (CommRingCat.of p.carrier))
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (hcov ▸ TopologicalSpace.Opens.mem_top (h.left.base z) : h.left.base z ∈ ⨆ i, V i)
  obtain ⟨a, ha⟩ := hfacY i T h (by rintro _ ⟨w, rfl⟩; rwa [Subsingleton.elim w z])
  exact Set.mem_iUnion.mpr ⟨i, pointsMap_class_mem_range _ (k i) p (a ≫ π i)
    ((hπeq i T a).trans (congrArg _ ha))⟩

/-- Let `f : U ⟶ M` be a surjective morphism of `S`-schemes with kernel pair `(t, s)`, and let `U`
be covered by `R`-invariant opens `V i`. If each `V i` has a surjective finite locally free morphism
to an open subscheme of `M`, compatible with `f`, then `f` is finite locally free. -/
theorem isFiniteLocallyFree_of_localAffineQuotients {S : Scheme.{u}} (G : GroupoidScheme S)
    {M : Over S} (f : G.objects ⟶ M) (hpb : IsPullback G.target G.source f f)
    (hsurj : Surjective f.left)
    {ι : Type*} (V : ι → G.objects.left.Opens) (hVinv : ∀ i, IsInvariantOpen G (V i))
    (hcov : ⨆ i, V i = ⊤)
    (hloc : ∀ i, ∃ (Z : Scheme.{u}) (mi : Z ⟶ M.left) (qi : (V i).toScheme ⟶ Z),
      AlgebraicGeometry.IsOpenImmersion mi ∧ IsFiniteLocallyFree qi ∧
      Function.Surjective qi.base ∧ qi ≫ mi = (V i).ι ≫ f.left) :
    IsFiniteLocallyFree f.left := by
  choose Z mi qi hmoi hqflf hqsurj hqfac using hloc
  let W (i : ι) : M.left.Opens := (mi i).opensRange
  have hWset (i : ι) : (W i : Set M.left) = f.left.base '' (V i : Set G.objects.left) := by
    have h : (mi i).base ∘ (qi i).base = f.left.base ∘ (V i).ι.base :=
      funext fun y ↦ congrArg (fun φ : (V i).toScheme ⟶ M.left ↦ φ.base y) (hqfac i)
    exact ((hqsurj i).range_comp _).symm.trans
      ((congrArg Set.range h).trans ((Set.range_comp _ _).trans (by rw [Scheme.Opens.range_ι])))
  have hWsup : iSup W = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj.surj z
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hcov ▸ TopologicalSpace.Opens.mem_top x : x ∈ ⨆ i, V i)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, (hWset i).ge ⟨x, hi, rfl⟩⟩
  choose α hα using fun i ↦ exists_iso_hom_comp_ι_eq (mi i) (W i) rfl
  refine isFiniteLocallyFree_of_isInvariantOpen_cover G f hpb V hVinv W hWsup hWset
    (fun i ↦ qi i ≫ (α i).hom) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [Category.assoc, hα, hqfac i]
  · exact MorphismProperty.RespectsIso.postcomp @IsFiniteLocallyFree _ _ (hqflf i)

section Representing

variable {S : Scheme.{u}} (G : GroupoidScheme S) (B : BigFppfSite.{u}) (hS : B.Contains S)
  (hU : B.Contains G.objects.left)
  {M : BigFppfOver B S hS} (ε : yoneda.obj M ≅ (quotientSheaf (BigFppfOver.topology B S hS)
    (Over.post B.inclusion : BigFppfOver B S hS ⥤ Over S) (groupoidPreRelation G)).obj)
  (p : siteObject B S hS hU G.objects.hom ⟶ M)
  (hp : yoneda.map p = quotientChart (BigFppfOver.topology B S hS)
    (Over.post B.inclusion : BigFppfOver B S hS ⥤ Over S) (siteObject B S hS hU G.objects.hom)
    (groupoidPreRelation G) ≫ ε.inv)

include hp

/-- An object `M` of the site that represents the quotient sheaf `U/R` has a functor of points
isomorphic to it, compatibly with the projections from `U`. -/
private theorem exists_isRepresented_of_yoneda_iso :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    ∃ hM : Presheaf.IsSheaf J (DCAG.Groupoids.points F (F.obj M)),
      ∃ q : quotientSheaf J F (groupoidPreRelation G) ⟶
          (⟨DCAG.Groupoids.points F (F.obj M), hM⟩ : Sheaf J (Type u)),
        IsIso q ∧ toQuotientSheaf J F (groupoidPreRelation G) ≫ q.hom =
          F.op.whiskerLeft (yoneda.map (F.map p)) := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : F.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  have : F.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
  let J := BigFppfOver.topology B S hS
  let Q : Sheaf J (Type u) :=
    ⟨_, BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS (F.obj M)⟩
  let q : quotientSheaf J F (groupoidPreRelation G) ≅ Q :=
    (fullyFaithfulSheafToPresheaf J (Type u)).preimageIso (ε.symm ≪≫ asIso (yonedaToPoints F M))
  refine ⟨Q.property, q.hom, inferInstance, ?_⟩
  ext T x
  obtain ⟨y, rfl⟩ := F.map_surjective (X := T.unop) (Y := siteObject B S hS hU G.objects.hom) x
  exact (congrArg (fun w ↦ (yonedaToPoints F M).app T w)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp T) y).symm).trans (F.map_comp y p)

/-- The morphism `U ⟶ M` to an object of the site that represents `U/R` is surjective. -/
private theorem surjective_of_yoneda_iso :
    Surjective ((BigFppfOver.toScheme B S hS).map p) := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  let J := BigFppfOver.topology B S hS
  have : Presheaf.IsLocallySurjective J (yoneda.map p) := by
    have : F.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
    have : F.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
    have := isLocallySurjective_quotientChart J F (siteObject B S hS hU G.objects.hom)
      (groupoidPreRelation G)
    rw [hp]
    infer_instance
  refine (surjective_iff _).mpr fun z ↦ ?_
  obtain ⟨W, gW, ⟨t, ht⟩, w, rfl⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS
    (Presheaf.imageSieve_mem J (yoneda.map p) (U := op M) (𝟙 M)) z
  obtain rfl : t ≫ p = gW := ht.trans (Category.comp_id gW)
  exact ⟨(BigFppfOver.toScheme B S hS).map t w,
    (congrArg (fun φ ↦ φ.base w) ((BigFppfOver.toScheme B S hS).map_comp t p)).symm⟩

/-- An `R`-invariant affine open `V` of `U` has a surjective finite locally free morphism to an open
subscheme of a scheme `M` that represents `U/R`, compatible with `U ⟶ M`. -/
private theorem exists_localQuotient_of_yoneda_iso [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source]
    {V : G.objects.left.Opens} (hVinv : IsInvariantOpen G V) (hVaff : IsAffineOpen V) :
    ∃ (Z : Scheme.{u}) (m : Z ⟶ (BigFppfOver.toScheme B S hS).obj M) (q : V.toScheme ⟶ Z),
      AlgebraicGeometry.IsOpenImmersion m ∧ IsFiniteLocallyFree q ∧ Function.Surjective q.base ∧
        q ≫ m = V.ι ≫ (BigFppfOver.toScheme B S hS).map p := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have : F.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  have : F.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
  obtain ⟨X, Y, π, gS, k, hk, -, hgoi, hgr, hπsurj, hπflf, hπeq, -⟩ :=
    exists_isOpenImmersion_chart_quotientSheaf_of_isInvariantOpen G B hS hU hVinv hVaff
  obtain ⟨g, rfl⟩ := F.map_surjective (X := Y) (Y := siteObject B S hS hU G.objects.hom) gS
  obtain ⟨m, hm⟩ := yoneda.map_surjective (k ≫ ε.inv)
  have hmoi : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map m) :=
    MorphismProperty.of_relative_map (F := yoneda) (f := m)
      (hm ▸ MorphismProperty.RespectsIso.postcomp _ ε.inv k hk)
  have h : yoneda.map π ≫ k = yoneda.map g ≫
      quotientChart (BigFppfOver.topology B S hS) F _ (groupoidPreRelation G) := by
    ext T a
    exact (hπeq T.unop a).trans (congrArg (fun w ↦ (toQuotientSheaf (BigFppfOver.topology B S hS) F
      (groupoidPreRelation G)).app T w) (F.map_comp a g).symm)
  have hrel : π ≫ m = g ≫ p := yoneda.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hm, hp, reassoc_of% h])
  obtain ⟨α, hα⟩ := exists_iso_hom_comp_ι_eq (F.map g).left V hgr
  refine ⟨_, (BigFppfOver.toScheme B S hS).map m, α.inv ≫ (BigFppfOver.toScheme B S hS).map π, hmoi,
    MorphismProperty.RespectsIso.precomp @IsFiniteLocallyFree α.inv _ hπflf,
    (MorphismProperty.RespectsIso.precomp @Surjective α.inv _ ⟨hπsurj⟩).surj, ?_⟩
  rw [Category.assoc, ← Functor.map_comp, hrel, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ (BigFppfOver.toScheme B S hS).map p) (α.inv_comp_eq.2 hα.symm)

end Representing

/-- Let `(U, R, s, t, c)` be a groupoid scheme over `S` with `s` and `t` finite locally free and
`(t, s)` an equivalence relation, and let `U` be covered by fewer `R`-invariant affine opens than
the cutoff of the site. Then there are a scheme `M` over `S` in the site and a finite locally free
surjective morphism `f : U ⟶ M` with `R = U ×_M U`, through which `M` represents the quotient sheaf
`U/R`. -/
@[stacks 07S6 "the quotient scheme and the three conclusion clauses, on a given site",
  sga "3 V 4.1" "invariant affine cover"]
theorem exists_quotientMap_isRepresented_of_isInvariantOpen_isAffineOpen_cover
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source]
    (B : BigFppfSite.{u}) (hS : B.Contains S) (hU : B.Contains G.objects.left)
    (hR : B.Contains G.arrows.left)
    {ι : Type u} (hι : #ι < B.cutoff) (V : ι → G.objects.left.Opens)
    (hVinv : ∀ i, IsInvariantOpen G (V i)) (hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i, V i = ⊤) :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    ∃ (M : Over S) (f : G.objects ⟶ M), B.Contains M.left ∧
      IsFiniteLocallyFree f.left ∧ Surjective f.left ∧
      IsPullback G.target G.source f f ∧
      ∃ hM : Presheaf.IsSheaf J (DCAG.Groupoids.points F M),
        ∃ q : quotientSheaf J F (groupoidPreRelation G) ⟶
            (⟨DCAG.Groupoids.points F M, hM⟩ : Sheaf J (Type u)),
          IsIso q ∧ toQuotientSheaf J F (groupoidPreRelation G) ≫ q.hom =
            F.op.whiskerLeft (yoneda.map f) := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  have := isRepresentable_quotientSheaf_of_isInvariantOpen_isAffineOpen_cover G B hS hU hι V
    hVinv hVaff hcov
  let M := (quotientSheaf (BigFppfOver.topology B S hS) F (groupoidPreRelation G)).obj.reprX
  let ε : yoneda.obj M ≅
      (quotientSheaf (BigFppfOver.topology B S hS) F (groupoidPreRelation G)).obj := Functor.reprW _
  obtain ⟨p, hp⟩ := yoneda.map_surjective (quotientChart (BigFppfOver.topology B S hS) F
    (siteObject B S hS hU G.objects.hom) (groupoidPreRelation G) ≫ ε.inv)
  have hrep := exists_isRepresented_of_yoneda_iso G B hS hU ε p hp
  have hsurj : Surjective (F.map p).left := surjective_of_yoneda_iso G B hS hU ε p hp
  have hpb := isPullback_of_quotientSheaf_isRepresented G (F.map p) B hS hU hR hrep
  exact ⟨F.obj M, F.map p, M.left.property,
    isFiniteLocallyFree_of_localAffineQuotients G (F.map p) hpb hsurj V hVinv hcov fun i ↦
      exists_localQuotient_of_yoneda_iso G B hS hU ε p hp (hVinv i) (hVaff i),
    hsurj, hpb, hrep⟩

/-- Let `(U, R, s, t, c)` be a groupoid scheme over `S` with `s` and `t` finite locally free and
`(t, s)` an equivalence relation, such that every nonempty closed subset of `U` contains a point `u`
whose class `t(s⁻¹({u}))` lies in an affine open. Then there are a scheme `M` over `S` in the site
and a finite locally free surjective morphism `f : U ⟶ M` with `R = U ×_M U`, through which `M`
represents the quotient sheaf `U/R`. -/
@[stacks 07S6 "the three conclusion clauses from the affine-orbit condition, on a given site",
  sga "3 V 4.1" "(iv)"]
theorem exists_quotientMap_isRepresented_of_affineOrbits {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source]
    (B : BigFppfSite.{u}) (hS : B.Contains S) (hU : B.Contains G.objects.left)
    (hR : B.Contains G.arrows.left)
    (horbit : ∀ Z : Set G.objects.left, IsClosed Z → Z.Nonempty →
      ∃ u ∈ Z, ∃ W : G.objects.left.Opens, IsAffineOpen W ∧
        G.target.left.base '' (G.source.left.base ⁻¹' {u}) ⊆ (W : Set G.objects.left)) :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    ∃ (M : Over S) (f : G.objects ⟶ M), B.Contains M.left ∧
      IsFiniteLocallyFree f.left ∧ Surjective f.left ∧
      IsPullback G.target G.source f f ∧
      ∃ hM : Presheaf.IsSheaf J (DCAG.Groupoids.points F M),
        ∃ q : quotientSheaf J F (groupoidPreRelation G) ⟶
            (⟨DCAG.Groupoids.points F M, hM⟩ : Sheaf J (Type u)),
          IsIso q ∧ toQuotientSheaf J F (groupoidPreRelation G) ≫ q.hom =
            F.op.whiskerLeft (yoneda.map f) := by
  classical
  obtain ⟨V, hVaff, hVinv, -, hcov⟩ :=
    GroupoidScheme.exists_invariantAffineOpen_iSup_eq_top G fun Z hZ hne ↦
      (horbit Z hZ hne).imp fun _ ⟨hu, W, hW, h⟩ ↦ ⟨hu, W, hW, Set.image_subset_iff.1 h⟩
  have hι : #{x : G.objects.left // GroupoidScheme.HasAffineOrbit G x} < B.cutoff :=
    (Cardinal.mk_subtype_le _).trans_lt <|
      (Scheme.mk_le_two_pow_size G.objects.left).trans_lt (B.cutoff_isStrongPrelimit hU)
  exact exists_quotientMap_isRepresented_of_isInvariantOpen_isAffineOpen_cover G B hS hU hR hι V
    hVinv hVaff hcov

/-- A groupoid scheme as in `exists_quotientMap_isRepresented_of_affineOrbits` that lies in some big
fppf site of `S` has a finite flat quotient. -/
@[stacks 07S6 "the finite flat quotient, given a big fppf site containing the groupoid",
  sga "3 V 4.1" "more general"]
theorem nonempty_finiteFlatQuotient_of_affineOrbits_of_bigFppfSite {S : Scheme.{u}}
    (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source]
    (B : BigFppfSite.{u}) (hS : B.Contains S) (hU : B.Contains G.objects.left)
    (hR : B.Contains G.arrows.left)
    (horbit : ∀ Z : Set G.objects.left, IsClosed Z → Z.Nonempty →
      ∃ u ∈ Z, ∃ W : G.objects.left.Opens, IsAffineOpen W ∧
        G.target.left.base '' (G.source.left.base ⁻¹' {u}) ⊆ (W : Set G.objects.left)) :
    Nonempty (FiniteFlatQuotient G) := by
  classical
  obtain ⟨M, f, -, hflf, hsurj, hpb, -⟩ :=
    exists_quotientMap_isRepresented_of_affineOrbits G B hS hU hR horbit
  exact ⟨finiteFlatQuotientOfIsPullback G f hflf hsurj hpb⟩

/-- Let `(U, R, s, t, c)` be a groupoid scheme over a scheme `S` such that

1. `s, t : R ⟶ U` are finite locally free,
2. `(t, s)` is an equivalence relation, and
3. every nonempty closed subset of `U` contains a point `u` whose class `t(s⁻¹({u}))` lies in an
   affine open of `U`.

Then there is a finite locally free surjective morphism `U ⟶ M` of schemes over `S` with
`R = U ×_M U`, and `M` represents the quotient sheaf `U/R` in the fppf topology. -/
@[stacks 07S6, sga "3 V 4.1" "more general", sga "3 V 7.1" "special case"]
theorem nonempty_finiteFlatQuotient_of_affineOrbits {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source]
    (horbit : ∀ Z : Set G.objects.left, IsClosed Z → Z.Nonempty →
      ∃ u ∈ Z, ∃ W : G.objects.left.Opens, IsAffineOpen W ∧
        G.target.left.base '' (G.source.left.base ⁻¹' {u}) ⊆ (W : Set G.objects.left)) :
    Nonempty (FiniteFlatQuotient G) := by
  obtain ⟨B, hB⟩ :=
    BigFppfSite.exists_containing ({S, G.objects.left, G.arrows.left} : Set Scheme.{u})
  exact nonempty_finiteFlatQuotient_of_affineOrbits_of_bigFppfSite G B (hB S (by simp))
    (hB _ (by simp)) (hB _ (by simp)) horbit

end AlgebraicGeometry.Space

end

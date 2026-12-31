/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/PointsOtherTopologies/SmallEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.CategoryTheory.Sites.Point.Map
public import Mathlib.CategoryTheory.Sites.Point.Over
public import Mathlib.CategoryTheory.Sites.Sieves.Basic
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.SetTheory.ZFC.PSet
public import Mathlib.Tactic.ENatToNat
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
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The small affine étale site

The small étale site of a scheme and its subsite of affine schemes, with standard étale coverings,
have the same topos.

## Main results

* `AlgebraicGeometry.SmallAffineEtale.inclusion_isSpecialCocontinuous`: the inclusion of the small
  affine étale site is a special cocontinuous functor.

## References

* [Stacks Project, Tag 04HR](https://stacks.math.columbia.edu/tag/04HR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Each scheme of a big étale site has a covering of the site by affine schemes. -/
private theorem exists_isCovering_isAffine (B : BigEtaleSite.{u}) (T : B.Scheme) :
    ∃ V : PreZeroHypercover.{u + 1} T, B.IsCovering ⟨T, V⟩ ∧
      ∀ i, IsAffine (B.inclusion.obj (V.X i)) ∧ Etale (B.inclusion.map (V.f i)) := by
  let A := (B.inclusion.obj T).affineOpenCover
  let U : (B.inclusion.obj T).OpenCover.{u + 1} := {
    I₀ := ULift.{u + 1, u} A.I₀
    X i := A.openCover.X i.down
    f i := A.openCover.f i.down
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      constructor
      · intro x
        obtain ⟨i, y, hy⟩ := A.openCover.exists_eq x
        exact ⟨ULift.up i, y, hy⟩
      · intro i
        exact A.openCover.map_prop i.down }
  obtain ⟨V, hV, -, β, hβ⟩ :=
    BigEtaleSite.exists_isCovering_tautologicallyEquivalent_openCover B T U
  refine ⟨V, hV, fun i ↦ ?_⟩
  obtain ⟨e, he⟩ := hβ i
  have : IsAffine (U.X (β i)) := by
    change IsAffine (A.openCover.X (β i).down)
    infer_instance
  have h : IsAffine ((V.map B.inclusion).X i) := IsAffine.of_isIso e.hom
  refine ⟨h, ?_⟩
  rw [← show e.hom ≫ U.f (β i) = B.inclusion.map (V.f i) by
    simpa [PreZeroHypercover.map] using he]
  have : IsOpenImmersion (U.f (β i)) := U.map_prop (β i)
  exact Etale.etale_comp e.hom (U.f (β i))

/-- Each object of the small étale site is covered by objects of the small affine étale site. -/
private theorem smallAffineEtale_isCoverDense
    (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    (SmallAffineEtale.inclusion B S hS).IsCoverDense
      (SmallEtale.topology B S hS) := by
  let K := SmallEtale.topology B S hS
  constructor
  intro X
  obtain ⟨V, hV, hVi⟩ := exists_isCovering_isAffine B X.obj.left
  let E : PreZeroHypercover X := {
    I₀ := V.I₀
    X i := ⟨Over.mk (V.f i ≫ X.obj.hom), by
      change Etale (B.inclusion.map (V.f i) ≫ B.inclusion.map X.obj.hom)
      have : Etale (B.inclusion.map (V.f i)) := (hVi i).2
      have : Etale (B.inclusion.map X.obj.hom) := X.property
      exact Etale.etale_comp _ _⟩
    f i := ObjectProperty.homMk (Over.homMk (V.f i) (by simp)) }
  have hmap : E.map (SmallEtale.inclusion B S hS ⋙
      BigEtaleOver.forget B S hS) = V := by
    ext <;> rfl
  have hE : SmallEtale.IsCovering B S hS ⟨X, E⟩ := by
    change B.IsCovering ⟨X.obj.left, E.map
      (SmallEtale.inclusion B S hS ⋙ BigEtaleOver.forget B S hS)⟩
    rwa [hmap]
  have hgen : Sieve.generate E.presieve₀ ∈ K X := by
    exact Precoverage.generate_mem_toGrothendieck
      (J := SmallEtale.precoverage B S hS) ⟨E, rfl, hE⟩
  apply K.superset_covering ?_ hgen
  rw [Sieve.generate_le_iff]
  rintro Y f ⟨i⟩
  let Aobj : SmallAffineEtale B S hS := ⟨E.X i, (hVi i).1⟩
  exact ⟨⟨Aobj, 𝟙 _, E.f i, by simp [Aobj]⟩⟩

/-- The family of morphisms of a big étale site that is given by an étale covering of `T` by affine
schemes of the site. -/
private noncomputable def affineCoverFamily (B : BigEtaleSite.{u}) {T : B.Scheme}
    (V : Scheme.AffineCover.{u + 1} @Etale (B.inclusion.obj T))
    (h : ∀ i, B.Contains (V.cover.X i)) : PreZeroHypercover.{u + 1} T where
  I₀ := V.cover.I₀
  X i := B.obj (V.cover.X i) (h i)
  f i := B.inclusion.preimage
    (show B.inclusion.obj (B.obj (V.cover.X i) (h i)) ⟶ B.inclusion.obj T from V.f i)

/-- The members of `affineCoverFamily` are those of the given covering. -/
private theorem map_affineCoverFamily_f (B : BigEtaleSite.{u}) {T : B.Scheme}
    (V : Scheme.AffineCover.{u + 1} @Etale (B.inclusion.obj T))
    (h : ∀ i, B.Contains (V.cover.X i)) (i : (affineCoverFamily B V h).I₀) :
    B.inclusion.map ((affineCoverFamily B V h).f i) = V.f i :=
  Functor.map_preimage _ _

/-- The family `affineCoverFamily` is an étale covering. -/
private theorem isEtaleCovering_affineCoverFamily (B : BigEtaleSite.{u}) {T : B.Scheme}
    (V : Scheme.AffineCover.{u + 1} @Etale (B.inclusion.obj T))
    (h : ∀ i, B.Contains (V.cover.X i)) : IsEtaleCovering ⟨T, affineCoverFamily B V h⟩ := by
  change ((affineCoverFamily B V h).map B.inclusion).presieve₀ ∈
    Scheme.etalePrecoverage (B.inclusion.obj T)
  rw [show (affineCoverFamily B V h).map B.inclusion = V.cover.toPreZeroHypercover by
    ext
    case f =>
      simp only [affineCoverFamily, Scheme.AffineCover.cover, PreZeroHypercover.map,
        ObjectProperty.ι_obj]
      refine heq_of_eq (funext fun i ↦ ?_)
      exact map_affineCoverFamily_f B V h i
    all_goals simp [affineCoverFamily, Scheme.AffineCover.cover, PreZeroHypercover.map]]
  simpa [Scheme.etalePrecoverage] using V.cover.mem₀

/-- An étale covering of an affine scheme by schemes of the site is refined by a finite one with
affine members. -/
private theorem exists_finite_affine_refinement (B : BigEtaleSite.{u}) (T : B.Scheme)
    [IsAffine (B.inclusion.obj T)] (E : PreZeroHypercover.{u + 1} T)
    (hE : IsEtaleCovering ⟨T, E⟩) :
    ∃ Q : PreZeroHypercover.{u + 1} T, IsEtaleCovering ⟨T, Q⟩ ∧ Finite Q.I₀ ∧
      ∀ i, IsAffine (B.inclusion.obj (Q.X i)) ∧
        (∃ j, ∃ g : Q.X i ⟶ E.X j, g ≫ E.f j = Q.f i) ∧ Etale (B.inclusion.map (Q.f i)) := by
  let U : Scheme.Cover Scheme.etalePrecoverage (B.inclusion.obj T) := {
    I₀ := E.I₀
    X i := B.inclusion.obj (E.X i)
    f i := B.inclusion.map (E.f i)
    mem₀ := hE }
  obtain ⟨V, q, hfin, hopen⟩ := finite_affine_refinement_etaleCover U
  have hV (i : V.cover.I₀) : B.Contains (V.cover.X i) :=
    have : IsOpenImmersion (q.h₀ i) := hopen i
    Scheme.size_lt_of_isOpenImmersion (q.h₀ i) (E.X (q.s₀ i)).property
  let Q := affineCoverFamily B V hV
  refine ⟨Q, isEtaleCovering_affineCoverFamily B V hV,
    by simpa [Q, affineCoverFamily, Scheme.AffineCover.cover] using hfin,
    fun k ↦ ⟨isAffine_Spec (V.X k), ⟨q.s₀ k, ?_⟩, ?_⟩⟩
  · refine ⟨B.inclusion.preimage (show
      B.inclusion.obj (Q.X k) ⟶ B.inclusion.obj (E.X (q.s₀ k)) from q.h₀ k), ?_⟩
    apply B.inclusion.map_injective
    rw [Functor.map_comp, Functor.map_preimage, map_affineCoverFamily_f B V hV k]
    simpa [Q, U, affineCoverFamily, Scheme.AffineCover.cover] using q.w₀ k
  · have hEtale : ∀ j, Etale (B.inclusion.map (E.f j)) :=
      (Scheme.presieve₀_mem_precoverage_iff (E.map B.inclusion)).mp hE |>.2
    have : IsOpenImmersion (q.h₀ k) := hopen k
    have : Etale (U.f (q.s₀ k)) := hEtale (q.s₀ k)
    have h : Etale (q.h₀ k ≫ U.f (q.s₀ k)) := by infer_instance
    rw [q.w₀ k] at h
    rwa [map_affineCoverFamily_f B V hV k]

/-- A chosen étale covering of an affine scheme is refined by a finite one with affine members. -/
private theorem finite_standard_refinement
    (B : BigEtaleSite.{u}) (T : B.Scheme)
    [IsAffine (B.inclusion.obj T)]
    (E : PreZeroHypercover T) (hE : B.IsCovering ⟨T, E⟩) :
    ∃ F : PreZeroHypercover T,
      B.IsCovering ⟨T, F⟩ ∧ Finite F.I₀ ∧
        (∀ i, IsAffine (B.inclusion.obj (F.X i))) ∧
        (∀ i, ∃ j, ∃ g : F.X i ⟶ E.X j, g ≫ E.f j = F.f i) ∧
        (∀ i, Etale (B.inclusion.map (F.f i))) := by
  obtain ⟨Q, hQ, _, hQi⟩ := exists_finite_affine_refinement B T E hE.1
  obtain ⟨R, hR, hcomb⟩ := B.exists_covering_rep ⟨T, Q⟩ hQ
  rcases R with ⟨Rtarget, Rfam⟩
  have htarget : T = Rtarget := hcomb.1
  cases htarget
  have hcomb' : PreZeroHypercover.CombinatoriallyEquivalent Q Rfam := hcomb.2
  let F := deduplicateFamily Q
  have hFet : IsEtaleCovering ⟨T, F⟩ := by
    change (F.map B.inclusion).presieve₀ ∈ Scheme.etalePrecoverage (B.inclusion.obj T)
    rw [PreZeroHypercover.presieve₀_map, deduplicateFamily_presieve₀,
      ← PreZeroHypercover.presieve₀_map]
    exact hQ
  have hF : B.IsCovering ⟨T, F⟩ :=
    ⟨hFet, (deduplicateFamily_card_le hcomb').trans hR.2⟩
  refine ⟨F, hF, deduplicateFamily_finite Q, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    obtain ⟨k, rfl⟩ := deduplicateFamily_index Q i
  · exact (hQi k).1
  · exact (hQi k).2.1
  · exact (hQi k).2.2

/-- Let `P` map to the schemes `E` and `X` over `U`, compatibly, and let `g ≫ π₂ = f` for the map
`π₂ : P ⟶ X`. Then `f`, followed by `X ⟶ U`, factors through `E ⟶ U`. -/
private theorem exists_over_lift {C : Type*} [Category C] {T : C} {X U E : Over T} (a : X ⟶ U)
    (e : E ⟶ U) {F P : C} (g : F ⟶ P) {π₁ : P ⟶ E.left} {π₂ : P ⟶ X.left}
    (hw : π₁ ≫ e.left = π₂ ≫ a.left) {f : F ⟶ X.left} (hg : g ≫ π₂ = f) :
    ∃ l : Over.mk (f ≫ X.hom) ⟶ E, l ≫ e = Over.homMk f ≫ a := by
  refine ⟨Over.homMk (g ≫ π₁) ?_, ?_⟩
  · calc
      (g ≫ π₁) ≫ E.hom = (g ≫ π₁ ≫ e.left) ≫ U.hom := by
        rw [← Over.w e]
        simp only [Category.assoc]
      _ = (g ≫ π₂ ≫ a.left) ≫ U.hom := by rw [hw]
      _ = f ≫ X.hom := by
        rw [← Category.assoc, hg, Category.assoc, Over.w a]
  · apply Over.OverMorphism.ext
    calc
      (g ≫ π₁) ≫ e.left = g ≫ π₁ ≫ e.left := Category.assoc _ _ _
      _ = g ≫ π₂ ≫ a.left := by rw [hw]
      _ = f ≫ a.left := by rw [← Category.assoc, hg]

/-- The family over `X`, in the big affine étale category, that is given by a family of affine
schemes over the underlying scheme of `X`. -/
private def affineOverFamily (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : BigAffineEtale B S hS)
    (F : PreZeroHypercover.{u + 1} ((BigAffineEtale.inclusion B S hS).obj X).left)
    (hF : ∀ i, IsAffine (B.inclusion.obj (F.X i))) : PreZeroHypercover.{u + 1} X where
  I₀ := F.I₀
  X i := ⟨Over.mk (F.f i ≫ ((BigAffineEtale.inclusion B S hS).obj X).hom), hF i⟩
  f i := ObjectProperty.homMk (Over.homMk (F.f i) (by rfl))

/-- The family `affineOverFamily` is a standard étale covering if the given family is a finite
covering of the site. -/
private theorem isCovering_affineOverFamily (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (X : BigAffineEtale B S hS)
    (F : PreZeroHypercover.{u + 1} ((BigAffineEtale.inclusion B S hS).obj X).left)
    (hF : ∀ i, IsAffine (B.inclusion.obj (F.X i))) (hfin : Finite F.I₀)
    (hcov : B.IsCovering ⟨((BigAffineEtale.inclusion B S hS).obj X).left, F⟩) :
    BigAffineEtale.IsCovering B S hS ⟨X, affineOverFamily B S hS X F hF⟩ := by
  let G := BigAffineEtale.inclusion B S hS
  simpa [BigAffineEtale.IsCovering, BigEtaleOver.IsStandardEtaleCovering,
    BigEtaleOver.IsCovering, affineOverFamily, G, PreZeroHypercover.map] using
      (show B.IsCovering ⟨(G.obj X).left, F.map (𝟭 _)⟩ ∧
        IsAffine ((BigEtaleOver.toScheme B S hS).obj (G.obj X)) ∧
        Finite F.I₀ ∧ ∀ i, IsAffine (B.inclusion.obj (F.X i)) from
        ⟨hcov, X.property, hfin, hF⟩)

/-- For an étale morphism `X ⟶ U` with `X` affine, a covering of `U` is refined, over `X`, by a
standard étale covering of `X`. -/
private theorem finite_affine_pullback_refinement
    (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (X : BigAffineEtale B S hS)
    (hXet : Etale (B.inclusion.map (X.obj.hom)))
    {U : BigEtaleOver B S hS}
    (a : (BigAffineEtale.inclusion B S hS).obj X ⟶ U)
    (E : PreZeroHypercover U)
    (hE : B.IsCovering ⟨U.left, E.map (BigEtaleOver.forget B S hS)⟩) :
    ∃ F : PreZeroHypercover.{u + 1} X,
      BigAffineEtale.IsCovering B S hS ⟨X, F⟩ ∧
      (∀ i, Sieve.generate E.presieve₀
        ((BigAffineEtale.inclusion B S hS).map (F.f i) ≫ a)) ∧
      (∀ i, Etale (B.inclusion.map
        ((BigAffineEtale.inclusion B S hS).obj (F.X i)).hom)) := by
  let G := BigAffineEtale.inclusion B S hS
  let forget := BigEtaleOver.forget B S hS
  let E₀ := E.map forget
  obtain ⟨P, π₁, π₂, hpb, hcov⟩ := B.coverings_isSite.2.2
    ⟨U.left, E₀⟩ hE (G.obj X).left a.left
  let P₀ : PreZeroHypercover (G.obj X).left := {
    I₀ := E₀.I₀
    X i := P i
    f i := π₂ i
  }
  have hcov₀ : B.IsCovering ⟨(G.obj X).left, P₀⟩ := by
    simpa [P₀, E₀, PreZeroHypercover.map] using hcov
  have : IsAffine (B.inclusion.obj (G.obj X).left) := X.property
  obtain ⟨F, hF, hfinite, hFaff, hrefine, hFetale⟩ :=
    finite_standard_refinement B (G.obj X).left P₀ hcov₀
  let F' := affineOverFamily B S hS X F hFaff
  have hFstruct : ∀ i, Etale (B.inclusion.map (F.f i ≫ (G.obj X).hom)) := by
    intro i
    have := hFetale i
    have : Etale (B.inclusion.map (G.obj X).hom) := hXet
    exact Etale.etale_comp (B.inclusion.map (F.f i)) (B.inclusion.map (G.obj X).hom)
  refine ⟨F', isCovering_affineOverFamily B S hS X F hFaff hfinite hF, ?_, ?_⟩
  · intro i
    obtain ⟨j, g, hg⟩ := hrefine i
    have hpbw : π₁ j ≫ (E.f j).left = π₂ j ≫ a.left := by
      simpa [E₀, PreZeroHypercover.map, forget] using (hpb j).w
    obtain ⟨l, hl⟩ := exists_over_lift a (E.f j) g hpbw hg
    exact ⟨E.X j, l, E.f j, ⟨j⟩, hl⟩
  · exact hFstruct

/-- Let `F` be fully faithful. If the image of `h` factors through the image of a member of the
family `E`, then `h` factors through that member. -/
private theorem generate_presieve₀_of_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {Y Z : C} (E : PreZeroHypercover Y) (h : Z ⟶ Y)
    (hh : Sieve.generate (E.map F).presieve₀ (F.map h)) : Sieve.generate E.presieve₀ h := by
  obtain ⟨_, g, _, ⟨j⟩, hcomp⟩ := hh
  refine ⟨E.X j, F.preimage g, E.f j, ⟨j⟩, F.map_injective ?_⟩
  exact (F.map_comp _ _).trans
    ((congrArg (· ≫ F.map (E.f j)) (F.map_preimage (X := Z) (Y := E.X j) g)).trans hcomp)

/-- An affine scheme étale over `S`, as an object of the big affine étale category. -/
private abbrev SmallAffineEtale.toBigAffine {B : BigEtaleSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} (X : SmallAffineEtale B S hS) : BigAffineEtale B S hS :=
  ⟨(SmallEtale.inclusion B S hS).obj ((SmallAffineEtale.inclusion B S hS).obj X), X.property⟩

/-- A family over `X` in the big affine étale category whose members are étale over `S`, as a family
in the small affine étale category. -/
private def smallAffineFamily {B : BigEtaleSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : SmallAffineEtale B S hS} (F : PreZeroHypercover.{u + 1} X.toBigAffine)
    (hF : ∀ i, Etale (B.inclusion.map ((BigAffineEtale.inclusion B S hS).obj (F.X i)).hom)) :
    PreZeroHypercover.{u + 1} X where
  I₀ := F.I₀
  X i := ⟨⟨(F.X i).obj, hF i⟩, (F.X i).property⟩
  f i := ObjectProperty.homMk (ObjectProperty.homMk
    ((BigAffineEtale.inclusion B S hS).map (F.f i)))

/-- The family `smallAffineFamily` is a covering if the given family is one. -/
private theorem isCovering_smallAffineFamily {B : BigEtaleSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X : SmallAffineEtale B S hS} (F : PreZeroHypercover.{u + 1} X.toBigAffine)
    (hF : ∀ i, Etale (B.inclusion.map ((BigAffineEtale.inclusion B S hS).obj (F.X i)).hom))
    (hcov : BigAffineEtale.IsCovering B S hS ⟨X.toBigAffine, F⟩) :
    SmallAffineEtale.IsCovering B S hS ⟨X, smallAffineFamily F hF⟩ := by
  have hFmap : (smallAffineFamily F hF).map
      (SmallAffineEtale.inclusion B S hS ⋙ SmallEtale.inclusion B S hS) =
      F.map (BigAffineEtale.inclusion B S hS) := by
    ext <;> rfl
  constructor
  · change BigEtaleOver.IsCovering B S hS ⟨X.toBigAffine.obj, (smallAffineFamily F hF).map
      (SmallAffineEtale.inclusion B S hS ⋙ SmallEtale.inclusion B S hS)⟩
    rw [hFmap]
    exact hcov.1
  · exact hcov.2.2.1

/-- Let `X` be affine and étale over `S` and `a : X ⟶ Y` a morphism to an object with a covering `E`
of the small étale site. The affine schemes over `X` whose map to `Y` factors through `E` cover `X`
in the small affine étale site. -/
private theorem functorPullback_generate_mem_topology {B : BigEtaleSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {Y : SmallEtale B S hS} (E : PreZeroHypercover.{u + 1} Y)
    (hE : SmallEtale.IsCovering B S hS ⟨Y, E⟩) (X : SmallAffineEtale B S hS)
    (a : (SmallAffineEtale.inclusion B S hS).obj X ⟶ Y) :
    ((Sieve.generate E.presieve₀).pullback a).functorPullback (SmallAffineEtale.inclusion B S hS) ∈
      SmallAffineEtale.topology B S hS X := by
  let Eover := E.map (SmallEtale.inclusion B S hS)
  have hEover : B.IsCovering ⟨Y.obj.left, Eover.map (BigEtaleOver.forget B S hS)⟩ := by
    simpa [Eover, SmallEtale.IsCovering, BigEtaleOver.IsCovering] using hE
  let aover : (BigAffineEtale.inclusion B S hS).obj X.toBigAffine ⟶
      (SmallEtale.inclusion B S hS).obj Y := (SmallEtale.inclusion B S hS).map a
  obtain ⟨F, hF, hRef, hEtale⟩ := finite_affine_pullback_refinement B S hS X.toBigAffine
    ((SmallAffineEtale.inclusion B S hS).obj X).property aover Eover hEover
  have hJ : Sieve.generate (smallAffineFamily F hEtale).presieve₀ ∈
      SmallAffineEtale.topology B S hS X :=
    Precoverage.generate_mem_toGrothendieck (J := SmallAffineEtale.precoverage B S hS)
      ⟨_, rfl, isCovering_smallAffineFamily F hEtale hF⟩
  apply (SmallAffineEtale.topology B S hS).superset_covering ?_ hJ
  rw [Sieve.generate_le_iff]
  rintro Z f ⟨i⟩
  exact generate_presieve₀_of_map (SmallEtale.inclusion B S hS) E
    ((SmallAffineEtale.inclusion B S hS).map ((smallAffineFamily F hEtale).f i) ≫ a) (hRef i)

/-- The inclusion of the small affine étale site into the small étale site is cocontinuous. -/
theorem smallAffineEtale_inclusion_isCocontinuous
    (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    (SmallAffineEtale.inclusion B S hS).IsCocontinuous
      (SmallAffineEtale.topology B S hS)
      (SmallEtale.topology B S hS) := by
  let G := SmallAffineEtale.inclusion B S hS
  let J := SmallAffineEtale.topology B S hS
  constructor
  have hSat : ∀ {Y : SmallEtale B S hS} {R : Sieve Y},
      (SmallEtale.precoverage B S hS).Saturate Y R →
      ∀ (X : SmallAffineEtale B S hS)
        (a : G.obj X ⟶ Y), (R.pullback a).functorPullback G ∈ J X := by
    intro Y R hR
    induction hR with
    | of Y P hP =>
      intro X a
      obtain ⟨E, rfl, hE⟩ := (SmallEtale.mem_precoverage_iff B S hS).mp hP
      exact functorPullback_generate_mem_topology E hE X a
    | top Y =>
      intro X a
      simp
    | pullback Y T hT Z f ih =>
      intro X a
      rw [← Sieve.pullback_comp]
      exact ih X (a ≫ f)
    | transitive Y T Q hT hQ ihT ihQ =>
      intro X a
      apply J.transitive (ihT X a)
      intro X' f hf
      rw [← Sieve.functorPullback_pullback]
      simpa [← Sieve.pullback_comp, Category.assoc] using ihQ hf X' (𝟙 _)
  intro X R hR
  change (SmallEtale.precoverage B S hS).Saturate (G.obj X) R at hR
  simpa [G] using hSat hR X (𝟙 _)

/-- The inclusion of the small affine étale site of a scheme into its small étale site is a special
cocontinuous functor. -/
@[stacks 04HR]
theorem SmallAffineEtale.inclusion_isSpecialCocontinuous
    (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    IsSpecialCocontinuous
      (SmallAffineEtale.topology B S hS)
      (SmallEtale.topology B S hS)
      (SmallAffineEtale.inclusion B S hS) := by
  let G := SmallAffineEtale.inclusion B S hS
  let P := SmallAffineEtale.precoverage B S hS
  let J := SmallAffineEtale.topology B S hS
  let K := SmallEtale.topology B S hS
  have : G.IsCoverDense K := by
    simpa [G, K] using smallAffineEtale_isCoverDense B S hS
  have hco : G.IsCocontinuous J K :=
    smallAffineEtale_inclusion_isCocontinuous B S hS
  have hPmap : P ≤ (K.toPrecoverage).comap G := by
    intro X R hR
    obtain ⟨E, hEq, hCover⟩ :=
      (SmallAffineEtale.mem_precoverage_iff B S hS).mp hR
    rw [Precoverage.mem_comap_iff, hEq, ← PreZeroHypercover.presieve₀_map,
      GrothendieckTopology.mem_toPrecoverage_iff]
    exact (SmallEtale.precoverage B S hS).generate_mem_toGrothendieck
      ((SmallEtale.mem_precoverage_iff B S hS).2
        ⟨E.map G, rfl, hCover.1⟩)
  have hle : J ≤ G.restrictedTopology K := by
    change P.toGrothendieck ≤ ((K.toPrecoverage).comap G).toGrothendieck
    exact Precoverage.toGrothendieck_monotone hPmap
  have hge : G.restrictedTopology K ≤ J := by
    intro X R hR
    have hpush : R.functorPushforward G ∈ K (G.obj X) :=
      (Functor.mem_restrictedTopology_iff (G := G) (K := K)).mp hR
    have hpull := Functor.cover_lift (G := G) (J := J) (K := K) hpush
    rwa [Sieve.functorPullback_functorPushforward_eq] at hpull
  change G.IsCocontinuous J K ∧ G.IsDenseSubsite J K
  refine ⟨hco, ?_⟩
  rw [le_antisymm hle hge]
  infer_instance

end AlgebraicGeometry

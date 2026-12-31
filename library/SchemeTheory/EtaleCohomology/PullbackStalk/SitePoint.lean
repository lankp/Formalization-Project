/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/PullbackStalk/SitePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.GeometricPointFiber
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Geometric points as points of the small étale site

## Main definitions

* `AlgebraicGeometry.geometricPointSitePoint`: the point of the small étale site of a scheme that a
  geometric point defines.

## References

* [Stacks Project, Tag 04FM](https://stacks.math.columbia.edu/tag/04FM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- A lift of a geometric point to an object `X` of the small étale site lifts to a member of every
étale covering of `X`. -/
theorem geometricPointFiber_exists_lift_of_mem_precoverage
    {X : SmallEtale B S hS} {P : Presieve X} (hP : P ∈ SmallEtale.precoverage B S hS X)
    (x : (geometricPointFiber B S hS s).obj X) :
    ∃ (Y : SmallEtale B S hS) (f : Y ⟶ X) (_ : Sieve.generate P f)
      (y : (geometricPointFiber B S hS s).obj Y),
      (geometricPointFiber B S hS s).map f y = x := by
  rcases (SmallEtale.mem_precoverage_iff (B := B) (S := S) (hS := hS)).mp hP
    with ⟨E, hEP, hE⟩
  let u := SmallEtale.inclusion B S hS ⋙ Over.forget (B.obj S hS)
  have hB : B.IsCovering ⟨u.obj X, E.map u⟩ := hE
  have hEt :
      (PreZeroHypercover.map (schemeBelowInclusion B.cutoff)
        (PreZeroHypercover.map u E)).presieve₀ ∈
        Scheme.etalePrecoverage
          ((schemeBelowInclusion B.cutoff).obj (u.obj X)) :=
    BigEtaleSite.IsCovering.etale hB
  have hcov := (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).mp hEt
  obtain ⟨i, y, hy⟩ := hcov.1 (x.1 default)
  change E.I₀ at i
  change (SmallEtale.toScheme B S hS).obj (E.X i) at y
  change ((SmallEtale.toScheme B S hS).map (E.f i)) y = x.1 default at hy
  have hfi : Etale ((SmallEtale.toScheme B S hS).map (E.f i)) := hcov.2 i
  obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
    ((SmallEtale.toScheme B S hS).map (E.f i)) x.1 y hy
  refine ⟨E.X i, E.f i, ?_,
    (⟨l, ?_⟩ : (geometricPointFiber B S hS s).obj (E.X i)), ?_⟩
  · rw [hEP]
    exact Sieve.le_generate _ _ _ (E.presieve₀_f i)
  · rw [← SmallEtale.toScheme_map_comp B S hS (E.f i), ← Category.assoc, hl]
    exact x.2
  · exact Subtype.ext hl

/-- Let `f : Y ⟶ X`, and `x` a lift of a geometric point to `Y` whose image lifts to a member of a
sieve `R` on `X`. Then `x` lifts to a member of the inverse image of `R`. -/
private theorem geometricPointFiber_exists_lift_pullback {X Y : SmallEtale B S hS} (R : Sieve X)
    (f : Y ⟶ X) (x : (geometricPointFiber B S hS s).obj Y)
    (h : ∃ (Z : SmallEtale B S hS) (g : Z ⟶ X) (_ : R g)
      (z : (geometricPointFiber B S hS s).obj Z),
      (geometricPointFiber B S hS s).map g z = (geometricPointFiber B S hS s).map f x) :
    ∃ (W : SmallEtale B S hS) (q : W ⟶ Y) (_ : R.pullback f q)
      (w : (geometricPointFiber B S hS s).obj W), (geometricPointFiber B S hS s).map q w = x := by
  obtain ⟨Z, g, hg, z, hz⟩ := h
  let G := geometricPointFiber B S hS s
  let a : G.elementsMk Z z ⟶ G.elementsMk X (G.map f x) :=
    Functor.Elements.homMk (x := G.elementsMk Z z) (y := G.elementsMk X (G.map f x)) g hz
  let b : G.elementsMk Y x ⟶ G.elementsMk X (G.map f x) :=
    Functor.Elements.homMk (x := G.elementsMk Y x) (y := G.elementsMk X (G.map f x)) f rfl
  obtain ⟨W, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs (G.elementsMk Z z) (G.elementsMk Y x)
  obtain ⟨W', e, he⟩ := IsCofilteredOrEmpty.cone_maps (p ≫ a) (q ≫ b)
  have h : e.hom ≫ p.hom ≫ g = e.hom ≫ q.hom ≫ f := congrArg Functor.Elements.Hom.hom he
  refine ⟨W'.obj, e.hom ≫ q.hom, ?_, W'.val, ?_⟩
  · change R ((e.hom ≫ q.hom) ≫ f)
    rw [Category.assoc, ← h, ← Category.assoc]
    exact R.downward_closed hg _
  · exact (Functor.map_comp_apply _ _ _ _).trans
      ((congrArg (G.map q.hom) e.map_val).trans q.map_val)

/-- A lift of a geometric point to an object `X` of the small étale site lifts to a member of every
covering sieve of `X`. -/
theorem geometricPointFiber_jointly_surjective
    {X : SmallEtale B S hS} (R : Sieve X) (hR : R ∈ SmallEtale.topology B S hS X)
    (x : (geometricPointFiber B S hS s).obj X) :
    ∃ (Y : SmallEtale B S hS) (f : Y ⟶ X) (_ : R f)
      (y : (geometricPointFiber B S hS s).obj Y),
      (geometricPointFiber B S hS s).map f y = x := by
  have hSat := (CategoryTheory.Precoverage.mem_toGrothendieck_iff
    (J := SmallEtale.precoverage B S hS)).mp hR
  clear hR
  induction hSat with
  | of X P hP =>
      exact geometricPointFiber_exists_lift_of_mem_precoverage B S hS s hP x
  | top X =>
      exact ⟨X, 𝟙 X, by simp, x, by simp⟩
  | pullback X R hSat Y f ih =>
      exact geometricPointFiber_exists_lift_pullback B S hS s R f x (ih _)
  | transitive X R T hR hlocal ihR ihlocal =>
      obtain ⟨Y, f, hf, y, hy⟩ := ihR x
      obtain ⟨Z, g, hg, z, hz⟩ := ihlocal hf y
      refine ⟨Z, g ≫ f, ?_, z, ?_⟩
      · simpa using hg
      · rw [Functor.map_comp_apply, hz, hy]

/-- The point of the small étale site of `S` that a geometric point `s` defines, with fibre functor
`U ↦ Hom_S(s, U)`. -/
@[stacks 04FM "the functor `u` defines a point of the small étale site"]
def geometricPointSitePoint :
    (SmallEtale.topology B S hS).Point where
  fiber := geometricPointFiber B S hS s
  isCofiltered := isCofiltered_geometricPointFiber_elements B S hS s
  initiallySmall := geometricPointFiber_initiallySmall B S hS s
  jointly_surjective := geometricPointFiber_jointly_surjective B S hS s

/-- The fibre functor of `geometricPointSitePoint` is `geometricPointFiber`. -/
@[simp]
theorem geometricPointSitePoint_fiber :
    (geometricPointSitePoint B S hS s).fiber = geometricPointFiber B S hS s :=
  rfl

end AlgebraicGeometry

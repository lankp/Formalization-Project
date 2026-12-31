/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleBasics/NormalCrossings/FlatPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleBasics.NormalCrossings.SmoothPullback

/-!
# Flat pullback of a strict normal crossings divisor

## Main results

* `DCAG.Divisors.isStrictNormalCrossingsDivisor_comap_of_flat`: for a flat morphism `f : Y ⟶ X`
  whose closed fibres `𝒪_{Y,y} ⧸ 𝔪_{f y} 𝒪_{Y,y}` are regular, the inverse image of a strict normal
  crossings divisor is one.

## References

* [Stacks Project, Tag 0CBP](https://stacks.math.columbia.edu/tag/0CBP)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Divisors

/-- The condition of a strict normal crossings divisor `D` at the image `p` of a point of `D`. -/
private theorem exists_isSystemOfParameters_of_eq {X : Scheme.{u}} [IsLocallyNoetherian X]
    (D : X.IdealSheafData) (hD : IsStrictNormalCrossingsDivisor D) (d : D.subscheme) (p : X)
    (h : p = D.subschemeι d) :
    IsRegularLocalRing (X.presheaf.stalk p) ∧ ∃ (rs : List (X.presheaf.stalk p)) (r : ℕ),
      IsLocalRing.IsSystemOfParameters rs ∧
      Ideal.ofList rs = IsLocalRing.maximalIdeal (X.presheaf.stalk p) ∧ 1 ≤ r ∧ r ≤ rs.length ∧
      RingHom.ker (eqToHom (congrArg X.presheaf.stalk h) ≫ D.subschemeι.stalkMap d).hom =
        Ideal.span {(rs.take r).prod} := by
  subst h
  simpa using hD.2 d

/-- The condition of a strict normal crossings divisor for the inverse image of `D` in `Y`, at a
point of `Y ×_X D`. -/
private theorem pullback_stalk_isSystemOfParameters_of_flat {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X) [AlgebraicGeometry.Flat f]
    (hfib : ∀ y : Y, IsRegularLocalRing ((Y.presheaf.stalk y) ⧸
      Ideal.map (f.stalkMap y).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (f y)))))
    (D : X.IdealSheafData) (hD : IsStrictNormalCrossingsDivisor D)
    (z : (pullback f D.subschemeι).carrier) :
    let x := pullback.fst f D.subschemeι z
    IsRegularLocalRing (Y.presheaf.stalk x) ∧
      ∃ (rs : List (Y.presheaf.stalk x)) (r : ℕ),
        IsLocalRing.IsSystemOfParameters rs ∧
        Ideal.ofList rs = IsLocalRing.maximalIdeal (Y.presheaf.stalk x) ∧
        1 ≤ r ∧ r ≤ rs.length ∧
        RingHom.ker ((pullback.fst f D.subschemeι).stalkMap z).hom =
          Ideal.span {(rs.take r).prod} := by
  classical
  let x := pullback.fst f D.subschemeι z
  let d := pullback.snd f D.subschemeι z
  have h : f x = D.subschemeι d :=
    congrArg (fun k : pullback f D.subschemeι ⟶ X ↦ k z) pullback.condition
  obtain ⟨hA, rs, r, hrs, hgen, hr, hrle, hk⟩ := exists_isSystemOfParameters_of_eq D hD d _ h
  let A := X.presheaf.stalk (f x)
  let B := Y.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat A B := AlgebraicGeometry.Flat.stalkMap f x
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have hF := hfib x
  have hB' := isRegularLocalRing_of_flat_of_regular_closedFibre A B hA hF
  obtain ⟨ts, hparams, hgens⟩ :=
    IsLocalRing.exists_isSystemOfParameters_append_of_flat (B := B) rs hrs hgen hF
  refine ⟨hB', rs.map (algebraMap A B) ++ ts, r, hparams, hgens, hr, ?_, ?_⟩
  · simpa only [List.length_append, List.length_map] using
      hrle.trans (Nat.le_add_right rs.length ts.length)
  · rw [ker_stalkMap_pullback_fst]
    change Ideal.map (algebraMap A B) (RingHom.ker (_ ≫ D.subschemeι.stalkMap d).hom) = _
    rw [hk, Ideal.map_span, Set.image_singleton]
    congr 1
    rw [List.take_append_of_le_length (by simpa using hrle), ← List.map_take, ← map_list_prod]

/-- Let `f : Y ⟶ X` be a flat morphism of locally Noetherian schemes such that the rings `𝒪_{Y,y} ⧸
𝔪_{f y} 𝒪_{Y,y}` are regular. The inverse image of a strict normal crossings divisor is a strict
normal crossings divisor. -/
theorem isStrictNormalCrossingsDivisor_comap_of_flat
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [AlgebraicGeometry.Flat f]
    (hfib : ∀ y : Y, IsRegularLocalRing ((Y.presheaf.stalk y) ⧸
      Ideal.map (f.stalkMap y).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (f y)))))
    (D : X.IdealSheafData) (hD : IsStrictNormalCrossingsDivisor D) :
    IsStrictNormalCrossingsDivisor (D.comap f) := by
  refine ⟨isPullbackDefined_of_flat f D hD.1, fun y ↦ ?_⟩
  set e := (D.comapIso f).hom with he'
  set g := pullback.fst f D.subschemeι with hg
  have H := pullback_stalk_isSystemOfParameters_of_flat f hfib D hD (e y)
  have H' : IsRegularLocalRing (Y.presheaf.stalk ((e ≫ g) y)) ∧
      ∃ (rs : List (Y.presheaf.stalk ((e ≫ g) y))) (r : ℕ),
        IsLocalRing.IsSystemOfParameters rs ∧
        Ideal.ofList rs = IsLocalRing.maximalIdeal (Y.presheaf.stalk ((e ≫ g) y)) ∧
        1 ≤ r ∧ r ≤ rs.length ∧
        RingHom.ker ((e ≫ g).stalkMap y).hom = Ideal.span {(rs.take r).prod} := by
    rw [ker_stalkMap_comp_of_isIso]
    exact H
  have he : e ≫ g = (D.comap f).subschemeι := D.comapIso_hom_fst f
  rw [he] at H'
  exact H'

end DCAG.Divisors

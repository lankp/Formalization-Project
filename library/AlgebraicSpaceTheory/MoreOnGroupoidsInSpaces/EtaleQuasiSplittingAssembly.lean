/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleQuasiSplittingAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleNeighbourhoodDerealization
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.QuasiSplittingEtaleScheme
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.StrongSplittingAffineLocalization

/-!
# Assembling the output of Stacks 04RY into a scheme-level étale quasi-splitting

Stacks 04RY produces, in the quasi-splitting situation of Stacks 04RV, an algebraic space `U'`
étale and separated over the object space of the realization of the groupoid scheme, a point of
`U'` over the chosen point with the same residue field, and a quasi-splitting of the restriction
of the *realization* to `U'`.  The consumer of Stacks 04RY in this library,
`DCAG.Groupoids.GroupoidScheme.EtaleQuasiSplitting`, asks instead for a *scheme* `U'` over `S`,
a separated étale morphism of schemes `U' ⟶ U`, the restriction `R|_{U'}` as a groupoid *scheme*,
and a quasi-splitting of that groupoid scheme.

This file assembles the first four of those from the first four of Stacks 04RY: the scheme and
the étale morphism are
`DCAG.Groupoids.GroupoidScheme.exists_etale_scheme_of_isRepresentable`, separatedness is
`DCAG.Groupoids.GroupoidScheme.isSeparated_of_isSeparated_realizationIso`, the restriction is
`AlgebraicGeometry.GroupoidScheme.restrict`, and the point is the fourth clause of Stacks 04RY
read on the scheme produced by the de-realization.  The remaining field, the quasi-splitting, is
supplied by the de-realization of an open finite subgroupoid, which is carried here as the
hypothesis `hderealize` and proved elsewhere.

## Main results

* `DCAG.Groupoids.GroupoidScheme.nonempty_etaleQuasiSplitting_of_derealization`: the output of
  Stacks 04RY, assembled into an étale quasi-splitting, given the de-realization of an open
  finite subgroupoid of a restricted realization.

## Implementation notes

The fourth clause of Stacks 04RY is stated for an arbitrary scheme of the site representing `U'`
and an arbitrary morphism of the site inducing the projection; the de-realization supplies
exactly such a pair, with the comparison isomorphism in the direction
`yoneda.obj X' ≅ U'`, so it is applied to its inverse.

The point of the object scheme of the restriction is the point of the neighbourhood transported
along the equality of object schemes recorded by
`AlgebraicGeometry.GroupoidScheme.Restriction`, and the two assertions about it — that it lies
over the chosen point and that the residue field extension is trivial — are transported with
`DCAG.Groupoids.GroupoidScheme.over_eqToHom_apply_symm` and
`AlgebraicGeometry.Scheme.residueFieldMap_comp`, the transport itself being an isomorphism.

Only the quasi-splitting needs the de-realization; the hypothesis is stated for an arbitrary
realization of the restriction, so that the result applies to
`AlgebraicGeometry.GroupoidScheme.restrict` and to any other.

## References

* [Stacks Project, Tag 04RK](https://stacks.math.columbia.edu/tag/04RK)
* [Stacks Project, Tag 04RV](https://stacks.math.columbia.edu/tag/04RV)
* [Stacks Project, Tag 04RY](https://stacks.math.columbia.edu/tag/04RY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids.GroupoidScheme

open AlgebraicGeometry.Space

/-- An open finite subgroupoid of the restriction of `G` along an étale separated morphism with a
point over `u` of the same residue field is an étale quasi-splitting of `G` at `u`. -/
private theorem nonempty_etaleQuasiSplitting_of_openFiniteSubgroupoid {S : Scheme.{u}}
    (G : GroupoidScheme S) {u : G.objects.left} {Y : Over S} (q : Y ⟶ G.objects)
    (hqsep : AlgebraicGeometry.IsSeparated q.left) (hqet : AlgebraicGeometry.Etale q.left)
    {u' : Y.left} (hu'base : q.left.base u' = u) (hu'iso : IsIso (q.left.residueFieldMap u'))
    (Q : OpenFiniteSubgroupoid (AlgebraicGeometry.GroupoidScheme.restrict G q).groupoid) :
    Nonempty (EtaleQuasiSplitting G u) := by
  let R := AlgebraicGeometry.GroupoidScheme.restrict G q
  have hback : (eqToHom R.objects_eq).left.base ((eqToHom R.objects_eq.symm).left.base u') = u' :=
    over_eqToHom_apply_symm _ u'
  refine ⟨{ objects := Y
            projection := q
            projection_isSeparated := hqsep
            projection_etale := hqet
            restriction := R
            point := (eqToHom R.objects_eq.symm).left.base u'
            point_over := ?_
            residueFieldMap_isIso := ?_
            splitting := Q.toQuasiSplitting _ }⟩
  · rw [R.mapObjects_eq, Over.comp_left, Scheme.Hom.comp_apply, hback]
    exact hu'base
  · rw [R.mapObjects_eq, Over.comp_left, Scheme.residueFieldMap_comp]
    have h1 : IsIso (q.left.residueFieldMap ((eqToHom R.objects_eq).left.base
        ((eqToHom R.objects_eq.symm).left.base u'))) := by
      rw [hback]
      exact hu'iso
    have hiso : IsIso (eqToHom R.objects_eq).left :=
      inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.objects_eq)))
    have h2 : IsIso ((eqToHom R.objects_eq).left.residueFieldMap
        ((eqToHom R.objects_eq.symm).left.base u')) := inferInstance
    exact IsIso.comp_isIso' h1 h2

/-- **The output of Stacks 04RY, assembled into a scheme-level étale quasi-splitting**, given the
de-realization of an open finite subgroupoid of a restricted realization. -/
theorem nonempty_etaleQuasiSplitting_of_derealization
    (D : AlgebraicGeometry.Space.QuasiSplittingSituation.{u})
    (C : AlgebraicGeometry.BigFppfSite.{u}) (hS : C.Contains D.S)
    (hU : C.Contains D.groupoid.objects.left)
    (hR : C.Contains D.groupoid.arrows.left)
    (hP : C.Contains (pullback D.groupoid.source D.groupoid.target).left)
    (hK : C.Contains (Spec (D.groupoid.objects.left.residueField D.u)))
    (hflat : AlgebraicGeometry.Flat D.groupoid.source.left)
    (hfp : AlgebraicGeometry.LocallyOfFinitePresentation D.groupoid.source.left)
    (hderealize : ∀ {Y : Over D.S} (hY : C.Contains Y.left) (q : Y ⟶ D.groupoid.objects)
      (U' : AlgebraicGeometry.AlgebraicSpaces C D.S hS)
      (g : U' ⟶ (D.groupoid.realization C hS hU hR hP).objects)
      (ε : yoneda.obj (schemeSiteObject C hS hY) ≅ U'.obj),
      ε.hom ≫ g.hom = yoneda.map (schemeSiteMap C hS hY hU q) →
      ∀ (R' : AlgebraicGeometry.GroupoidScheme.Restriction D.groupoid q),
        AlgebraicGeometry.GroupoidInAlgebraicSpaces.OpenFiniteSubgroupoid
            (AlgebraicGeometry.GroupoidInAlgebraicSpaces.restrict
              (D.groupoid.realization C hS hU hR hP) g).groupoid →
          Nonempty (OpenFiniteSubgroupoid R'.groupoid)) :
    Nonempty (EtaleQuasiSplitting D.groupoid D.u) := by
  obtain ⟨U', g, hrep, hetale, hsep, v, hv, hqs, hpt⟩ :=
    exists_quasiSplit_separated_scheme_of_quasiSplittingSituation D C hS hU hR hP hK hflat hfp
  obtain ⟨Y, hY, q, ε, hqet, hεg⟩ :=
    exists_etale_scheme_of_isRepresentable D.groupoid C hS hU hR hP U' hrep g hetale
  obtain ⟨u', hu'base, hu'iso⟩ := hpt (schemeSiteObject C hS hY) ε.symm
    (schemeSiteMap C hS hY hU q) hεg.symm
  have hqleft : (AlgebraicGeometry.BigFppfOver.toScheme C D.S hS).map
      (schemeSiteMap C hS hY hU q) = q.left :=
    toScheme_map_schemeSiteMap_eq C hS hY hU q
  rw [hqleft] at hu'base hu'iso
  have hqsep : AlgebraicGeometry.IsSeparated q.left :=
    isSeparated_of_isSeparated_realizationIso D.groupoid C hS hU hR hP hY q U' g ε hεg hsep
  obtain ⟨P⟩ := hqs
  obtain ⟨Q⟩ := hderealize hY q U' g ε hεg
    (AlgebraicGeometry.GroupoidScheme.restrict D.groupoid q) P.toOpenFiniteSubgroupoid
  exact nonempty_etaleQuasiSplitting_of_openFiniteSubgroupoid D.groupoid q hqsep hqet hu'base
    hu'iso Q

end DCAG.Groupoids.GroupoidScheme

end

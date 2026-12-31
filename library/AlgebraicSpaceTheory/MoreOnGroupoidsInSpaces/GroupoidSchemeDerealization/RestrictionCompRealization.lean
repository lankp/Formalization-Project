/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidSchemeDerealization/
RestrictionCompRealization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeDerealization.RestrictionIdentityInverse

/-!
# Schemes étale over the objects of a groupoid scheme

An algebraic space with representable underlying presheaf that is étale over the object space of
the realization of a groupoid scheme is represented by a scheme étale over the object scheme:
`DCAG.Groupoids.GroupoidScheme.exists_etale_scheme_of_isRepresentable`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace DCAG.Groupoids.GroupoidScheme

open AlgebraicGeometry.Space

variable {S : Scheme.{u}}

/-- **De-realization of an étale neighbourhood.**  An algebraic space with representable
underlying presheaf, étale over the object space of the realization of a groupoid scheme, is the
space represented by a scheme over `S` which is étale over the object scheme. -/
theorem exists_etale_scheme_of_isRepresentable (G : GroupoidScheme S) (C : BigFppfSite.{u})
    (hS : C.Contains S) (hU : C.Contains G.objects.left) (hR : C.Contains G.arrows.left)
    (hP : C.Contains (pullback G.source G.target).left) (U' : AlgebraicSpaces C S hS)
    (hU' : U'.obj.IsRepresentable) (g : U' ⟶ (G.realization C hS hU hR hP).objects)
    (hg : IsEtale C S hS g.hom) :
    ∃ (Y : Over S) (hY : C.Contains Y.left) (q : Y ⟶ G.objects)
      (e : yoneda.obj (schemeSiteObject C hS hY) ≅ U'.obj),
      AlgebraicGeometry.Etale q.left ∧
        e.hom ≫ g.hom = yoneda.map (schemeSiteMap C hS hY hU q) := by
  have hspec := derealize_spec C hS U'.obj hU g.hom
  have hpre : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme C S hS)).presheaf
      (yoneda.map (schemeSiteMap C hS (contains_representingScheme C hS U'.obj) hU
        (derealize C hS U'.obj hU g.hom))) := by
    rw [hspec]
    exact presheaf_etale_of_isEtale_iso C hS U'.obj (representingSchemeIso C hS U'.obj).symm
      g.hom hg
  have hetale := (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff C S hS
    @AlgebraicGeometry.Etale.{u}
    (schemeSiteMap C hS (contains_representingScheme C hS U'.obj) hU
      (derealize C hS U'.obj hU g.hom))).1 hpre
  rw [toScheme_map_schemeSiteMap_eq] at hetale
  exact ⟨representingScheme C hS U'.obj, contains_representingScheme C hS U'.obj,
    derealize C hS U'.obj hU g.hom, (representingSchemeIso C hS U'.obj).symm, hetale, hspec.symm⟩

end DCAG.Groupoids.GroupoidScheme

end

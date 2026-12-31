/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/GlobalSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.InvertibleSituation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBundle.Basic
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.Divisors.ProjectiveBundle.TrivializedQuotientRestrict
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist

/-!
# The section of a projective bundle given by an invertible quotient

Let `F` be a quasi-coherent module on `X` and `q : F ⟶ L` an epimorphism onto an invertible module.
The affine opens on which `L` is trivial form a basis of `X`. Over each of them `q` gives a section
of `π : 𝐏(F) ⟶ X`, compatibly with inclusions, and these sections glue to a section of `π` over `X`.

## Main definitions

* `DCAG.RelativeProj.TrivAffineOpens`: the affine opens on which `L` is trivial.
* `DCAG.RelativeProj.trivCover`: the open cover of `X` by them.
* `DCAG.RelativeProj.globalSection`: the section `X ⟶ 𝐏(F)`.

## Main results

* `DCAG.RelativeProj.exists_trivAffineOpen_mem_le`: the affine opens on which `L` is trivial form a
  basis.
* `DCAG.RelativeProj.globalSection_comp_projectiveBundleToBase`: the morphism is a section of `π`.
* `DCAG.RelativeProj.ι_comp_globalSection_eq_localSection`: its restriction to an open of the cover
  is the local section there.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.ProjInvertibleLocus

universe u

namespace DCAG.RelativeProj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable {X : Scheme.{u}} {F L : X.Modules} [F.IsQuasicoherent]
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- The affine opens of `X` on which `L` is trivial. -/
public def TrivAffineOpens (L : X.Modules) : Type u :=
  {V : X.affineOpens //
    Nonempty (L.over V.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over V.1))}

/-- The trivializing affine opens are ordered by inclusion. -/
public instance : Preorder (TrivAffineOpens L) :=
  inferInstanceAs <| Preorder {V : X.affineOpens //
    Nonempty (L.over V.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over V.1))}

/-- The affine opens on which `L` is trivial form a basis of the topology of `X`. -/
public theorem exists_trivAffineOpen_mem_le {U : X.Opens} {x : X} (hxU : x ∈ U) :
    ∃ V : TrivAffineOpens L, x ∈ V.1.1 ∧ V.1.1 ≤ U := by
  obtain ⟨V₀, hxV₀, ⟨e₀⟩⟩ := (invertibleSituation L).exists_trivializing_affineOpen x
  obtain ⟨W, hWaff, hxW, hWle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ V₀.1 ⊓ U from ⟨hxV₀, hxU⟩)
  have hWV₀ : W ≤ V₀.1 := fun _ hy ↦ (hWle hy).1
  obtain ⟨e, -⟩ := exists_overIsoUnit_restrictIsoUnitOfOverIsoUnit_eq W L
    (restrictTrivializationOfLE hWV₀ L (restrictIsoUnitOfOverIsoUnit V₀.1 L e₀))
  exact ⟨⟨⟨W, hWaff⟩, ⟨e⟩⟩, hxW, fun _ hy ↦ (hWle hy).2⟩

variable (L) in
/-- The open cover of `X` by the affine opens on which `L` is trivial. -/
@[simps I₀ X f]
public def trivCover : X.OpenCover where
  I₀ := TrivAffineOpens L
  X V := V.1.1
  f V := V.1.1.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨V, hxV, -⟩ := exists_trivAffineOpen_mem_le (L := L) (U := ⊤) (x := x) trivial
    exact ⟨V, ⟨x, hxV⟩, rfl⟩

/-- The index type of the cover is ordered by inclusion. -/
public instance : Preorder (trivCover L).I₀ :=
  inferInstanceAs <| Preorder (TrivAffineOpens L)

/-- The cover is locally directed by inclusion. -/
public instance : (trivCover L).LocallyDirected :=
  .ofIsBasisOpensRange
    (fun {i j} ↦ by
      change i.1.1 ≤ j.1.1 ↔
        Scheme.Hom.opensRange i.1.1.ι ≤ Scheme.Hom.opensRange j.1.1.ι
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]) <| by
    have hfun : (fun i : (trivCover L).I₀ ↦ Scheme.Hom.opensRange ((trivCover L).f i)) =
        (fun i : TrivAffineOpens L ↦ i.1.1) :=
      funext fun i ↦ Scheme.Opens.opensRange_ι i.1.1
    rw [hfun, TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hxU
    obtain ⟨V, hxV, hVU⟩ := exists_trivAffineOpen_mem_le (L := L) hxU
    exact ⟨V.1.1, ⟨V, rfl⟩, hxV, hVU⟩

/-- The transition maps of the cover are the inclusions. -/
@[simp]
public theorem trivCover_trans {V W : TrivAffineOpens L} (hVW : V ≤ W) :
    Scheme.Cover.trans (trivCover L) (homOfLE hVW) = X.homOfLE hVW :=
  rfl

/-- An epimorphism from a quasi-coherent module onto an invertible one is surjective on the sections
over every affine open. -/
public theorem surjective_app_of_isAffineOpen_of_epi (q : F ⟶ L) [Epi q] {V : X.Opens}
    (hV : IsAffineOpen V) : Function.Surjective (q.val.app (op V)) := by
  have : L.IsQuasicoherent :=
    have : DCAG.Ample.IsInvertibleModule X L := ‹_›
    DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  exact DCAG.SectionEpiAffine.surjective_app_of_isAffineOpen X q V hV

/-- The local section of `π` over an affine open on which `L` is trivial, for a chosen
trivialization. -/
public def localSectionFamily (q : F ⟶ L) [Epi q] (V : TrivAffineOpens L) :
    V.1.1.toScheme ⟶ projectiveBundle X F :=
  localSection V.1.1 q V.2.some V.1.2 (surjective_app_of_isAffineOpen_of_epi q V.1.2)

/-- The local sections are compatible with the transition maps of the cover. -/
public theorem trans_comp_localSectionFamily (q : F ⟶ L) [Epi q]
    {V W : TrivAffineOpens L} (hVW : V ⟶ W) :
    Scheme.Cover.trans (trivCover L) hVW ≫ localSectionFamily q W = localSectionFamily q V :=
  homOfLE_comp_localSection_eq q W.2.some V.2.some (leOfHom hVW) V.1.2 W.1.2
    (surjective_app_of_isAffineOpen_of_epi q W.1.2) (surjective_app_of_isAffineOpen_of_epi q V.1.2)

/-- The section of `π : 𝐏(F) ⟶ X` given by an epimorphism `q : F ⟶ L` onto an invertible module. -/
public def globalSection (q : F ⟶ L) [Epi q] : X ⟶ projectiveBundle X F :=
  (trivCover L).glueMorphismsOfLocallyDirected (localSectionFamily q)
    (trans_comp_localSectionFamily q)

/-- The restriction of `globalSection q` to an open of the cover is the local section there. -/
public theorem ι_comp_globalSection (q : F ⟶ L) [Epi q] (V : TrivAffineOpens L) :
    V.1.1.ι ≫ globalSection q = localSectionFamily q V :=
  Scheme.OpenCover.map_glueMorphismsOfLocallyDirected (trivCover L) (localSectionFamily q)
    (trans_comp_localSectionFamily q) V

/-- The morphism `globalSection q` is a section of `π`. -/
public theorem globalSection_comp_projectiveBundleToBase (q : F ⟶ L) [Epi q] :
    globalSection q ≫ projectiveBundleToBase X F = 𝟙 X := by
  refine (trivCover L).hom_ext _ _ fun V ↦ ?_
  rw [← Category.assoc]
  exact (congrArg (· ≫ projectiveBundleToBase X F) (ι_comp_globalSection q V)).trans
    ((localSection_comp_projectiveBundleToBase V.1.1 q V.2.some V.1.2
      (surjective_app_of_isAffineOpen_of_epi q V.1.2)).trans (Category.comp_id _).symm)

/-- The restriction of `globalSection q` to an open of the cover is the local section given by any
trivialization of `L` there. -/
public theorem ι_comp_globalSection_eq_localSection (q : F ⟶ L) [Epi q] (V : TrivAffineOpens L)
    (e : L.over V.1.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over V.1.1))
    (hq : Function.Surjective (q.val.app (op V.1.1))) :
    V.1.1.ι ≫ globalSection q = localSection V.1.1 q e V.1.2 hq :=
  (ι_comp_globalSection q V).trans
    (localSection_congr V.1.1 q V.1.2 V.2.some e
      (surjective_app_of_isAffineOpen_of_epi q V.1.2) hq)

end DCAG.RelativeProj

end

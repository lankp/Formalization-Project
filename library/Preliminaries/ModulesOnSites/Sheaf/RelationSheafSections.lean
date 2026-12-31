/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RelationSheafSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackRelationSheaf
public import Preliminaries.SitesAndSheaves.Topos.TypeSheafSections

/-!
# The sections of the sheaf of relations

Let `F` be a sheaf of modules on a ringed site.

## Main definitions

* `DCAG.Sheaves.RelationSheaf.relationSheafSectionsEquiv`: the sections over `U` of the sheaf of
  relations are the relations between `n` sections of `F` over `U`.
* `DCAG.Sheaves.RelationSheaf.relationSheafIso`: this bijection as an isomorphism of presheaves.

## References

* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Sheaf CategoryTheory.Functor

universe w v u

namespace DCAG.Sheaves.RelationSheaf

/-! ### The element calculus of the ambient product -/

section Ambient

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{w} R) (n : ℕ) (X : Cᵒᵖ)

/-- The section of `Rⁿ ⨯ Mⁿ` over `X` with prescribed coefficients and elements. -/
def ambientMk (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (s : Fin n → (sectionsFunctor J X).obj (moduleSheaf R M)) :
    (sectionsFunctor J X).obj (relationAmbient R M n) :=
  prodObjMk (P := sectionsFunctor.{w} J X)
    (A := ∏ᶜ fun _ : Fin n => ringSheaf R) (B := ∏ᶜ fun _ : Fin n => moduleSheaf R M)
    (piObjMk (P := sectionsFunctor.{w} J X) (A := fun _ : Fin n => ringSheaf R) a)
    (piObjMk (P := sectionsFunctor.{w} J X) (A := fun _ : Fin n => moduleSheaf R M) s)

/-- The `i`-th coefficient of `ambientMk a s` is `a i`. -/
@[simp]
lemma map_relationCoeff_ambientMk (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (s : Fin n → (sectionsFunctor J X).obj (moduleSheaf R M)) (i : Fin n) :
    (sectionsFunctor J X).map (relationCoeff R M n i) (ambientMk R M n X a s) = a i := by
  rw [relationCoeff, Functor.map_comp_apply, ambientMk, map_fst_prodObjMk, map_piπ_piObjMk]

/-- The `i`-th element of `ambientMk a s` is `s i`. -/
@[simp]
lemma map_relationElt_ambientMk (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (s : Fin n → (sectionsFunctor J X).obj (moduleSheaf R M)) (i : Fin n) :
    (sectionsFunctor J X).map (relationElt R M n i) (ambientMk R M n X a s) = s i := by
  rw [relationElt, Functor.map_comp_apply, ambientMk, map_snd_prodObjMk, map_piπ_piObjMk]

/-- Two sections of `Rⁿ ⨯ Mⁿ` with the same coefficients and the same elements agree. -/
lemma ambient_ext {p q : (sectionsFunctor J X).obj (relationAmbient R M n)}
    (hc : ∀ i : Fin n, (sectionsFunctor J X).map (relationCoeff R M n i) p =
      (sectionsFunctor J X).map (relationCoeff R M n i) q)
    (he : ∀ i : Fin n, (sectionsFunctor J X).map (relationElt R M n i) p =
      (sectionsFunctor J X).map (relationElt R M n i) q) :
    p = q := by
  refine prodObjMk_ext (piObjMk_ext fun i => ?_) (piObjMk_ext fun i => ?_)
  · have h := hc i
    rw [relationCoeff, Functor.map_comp_apply, Functor.map_comp_apply] at h
    exact h
  · have h := he i
    rw [relationElt, Functor.map_comp_apply, Functor.map_comp_apply] at h
    exact h

/-- Every section of `Rⁿ ⨯ Mⁿ` is `ambientMk` of its coefficients and its elements. -/
@[simp]
lemma ambientMk_map_relationCoeff_map_relationElt
    (p : (sectionsFunctor J X).obj (relationAmbient R M n)) :
    ambientMk R M n X (fun i => (sectionsFunctor J X).map (relationCoeff R M n i) p)
        (fun i => (sectionsFunctor J X).map (relationElt R M n i) p) = p :=
  ambient_ext R M n X (fun i => map_relationCoeff_ambientMk R M n X _ _ i)
    (fun i => map_relationElt_ambientMk R M n X _ _ i)

/-- The contraction of `ambientMk a s` is `∑ᵢ aᵢ • sᵢ`. -/
lemma map_relationContract_ambientMk (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (s : Fin n → (sectionsFunctor J X).obj (moduleSheaf R M)) :
    (sectionsFunctor J X).map (relationContract R M n) (ambientMk R M n X a s) =
      ∑ i : Fin n, a i • s i := by
  rw [sections_relationContract]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_relationCoeff_ambientMk, map_relationElt_ambientMk]

/-- The coefficients and the elements of a section of the sheaf of `n`-term relations do satisfy the
relation. -/
lemma sum_smul_relationIota_eq_zero (y : (relationSheaf R M n).obj.obj X) :
    ∑ i : Fin n, (sectionsFunctor J X).map (relationCoeff R M n i)
          ((relationIota R M n).hom.app X y) •
        (sectionsFunctor J X).map (relationElt R M n i)
          ((relationIota R M n).hom.app X y) = 0 :=
  (sections_relationContract R M n X _).symm.trans
    ((DCAG.Sheaves.TypeSheaf.equalizer_ι_app_condition (relationContract R M n) 0 X y).trans
      (sectionsFunctor_map_hom_moduleZero X _))

end Ambient

/-! ### Restriction of coefficients and elements -/

section Restriction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{w} R) (n : ℕ)

/-- The `i`-th coefficient of the restriction of a section of `Rⁿ ⨯ Mⁿ` is the restriction of
its `i`-th coefficient. -/
lemma map_relationCoeff_obj_map {X Y : Cᵒᵖ} (g : X ⟶ Y) (i : Fin n)
    (p : (sectionsFunctor J X).obj (relationAmbient R M n)) :
    (sectionsFunctor J Y).map (relationCoeff R M n i)
        ((relationAmbient R M n).obj.map g p) =
      (R.obj.map g).hom ((sectionsFunctor J X).map (relationCoeff R M n i) p) :=
  (natTrans_app_map_apply (P := sectionsFunctor J X) (Q := sectionsFunctor J Y)
    (sectionsRestrict g) (relationCoeff R M n i) p).symm

/-- The `i`-th element of the restriction of a section of `Rⁿ ⨯ Mⁿ` is the restriction of its
`i`-th element. -/
lemma map_relationElt_obj_map {X Y : Cᵒᵖ} (g : X ⟶ Y) (i : Fin n)
    (p : (sectionsFunctor J X).obj (relationAmbient R M n)) :
    (sectionsFunctor J Y).map (relationElt R M n i)
        ((relationAmbient R M n).obj.map g p) =
      (M.val.map g).hom ((sectionsFunctor J X).map (relationElt R M n i) p) :=
  (natTrans_app_map_apply (P := sectionsFunctor J X) (Q := sectionsFunctor J Y)
    (sectionsRestrict g) (relationElt R M n i) p).symm

end Restriction

/-! ### The sections of the sheaf of relations -/

section Comparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The sections over `X` of the sheaf of `n`-term relations are the `n`-term relations. -/
def relationSheafSectionsEquiv (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) (n : ℕ) (X : Cᵒᵖ) :
    (DCAG.Sheaves.RelationSheaf.relationSheaf
        (DCAG.commRingSheafToRingSheaf O) F n).obj.obj X ≃
      DCAG.SheafOfModules.RelationData O F X n where
  toFun y :=
    { coeffs := fun i => (sectionsFunctor J X).map
        (relationCoeff (DCAG.commRingSheafToRingSheaf O) F n i)
        ((relationIota (DCAG.commRingSheafToRingSheaf O) F n).hom.app X y)
      elts := fun i => (sectionsFunctor J X).map
        (relationElt (DCAG.commRingSheafToRingSheaf O) F n i)
        ((relationIota (DCAG.commRingSheafToRingSheaf O) F n).hom.app X y)
      relation := sum_smul_relationIota_eq_zero (DCAG.commRingSheafToRingSheaf O) F n X y }
  invFun p :=
    (DCAG.Sheaves.TypeSheaf.equalizerSectionsEquiv
        (relationContract (DCAG.commRingSheafToRingSheaf O) F n) 0 X).symm
      ⟨ambientMk (DCAG.commRingSheafToRingSheaf O) F n X p.coeffs p.elts,
        (map_relationContract_ambientMk (DCAG.commRingSheafToRingSheaf O) F n X
            p.coeffs p.elts).trans
          (p.relation.trans (sectionsFunctor_map_hom_moduleZero X _).symm)⟩
  left_inv y := (Equiv.symm_apply_eq _).2 (Subtype.ext
      (ambientMk_map_relationCoeff_map_relationElt (DCAG.commRingSheafToRingSheaf O) F n X
        ((relationIota (DCAG.commRingSheafToRingSheaf O) F n).hom.app X y)))
  right_inv p := by
    refine DCAG.SheafOfModules.RelationData.ext (funext fun i => ?_) (funext fun i => ?_)
    · refine (congrArg (fun z => (sectionsFunctor J X).map
          (relationCoeff (DCAG.commRingSheafToRingSheaf O) F n i) z)
        (DCAG.Sheaves.TypeSheaf.equalizerSectionsEquiv_symm_apply
          (relationContract (DCAG.commRingSheafToRingSheaf O) F n) 0 X _)).trans ?_
      exact map_relationCoeff_ambientMk (DCAG.commRingSheafToRingSheaf O) F n X _ _ i
    · refine (congrArg (fun z => (sectionsFunctor J X).map
          (relationElt (DCAG.commRingSheafToRingSheaf O) F n i) z)
        (DCAG.Sheaves.TypeSheaf.equalizerSectionsEquiv_symm_apply
          (relationContract (DCAG.commRingSheafToRingSheaf O) F n) 0 X _)).trans ?_
      exact map_relationElt_ambientMk (DCAG.commRingSheafToRingSheaf O) F n X _ _ i

variable (O : Sheaf J CommRingCat.{w})
  (F : _root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) (n : ℕ)

/-- The coefficients of the relation attached to a section of the sheaf of `n`-term relations
are the images of its underlying section of `Oⁿ ⨯ Fⁿ` under the coefficient projections. -/
@[simp]
lemma relationSheafSectionsEquiv_coeffs (X : Cᵒᵖ)
    (y : (relationSheaf (DCAG.commRingSheafToRingSheaf O) F n).obj.obj X) (i : Fin n) :
    (relationSheafSectionsEquiv O F n X y).coeffs i =
      (sectionsFunctor J X).map (relationCoeff (DCAG.commRingSheafToRingSheaf O) F n i)
        ((relationIota (DCAG.commRingSheafToRingSheaf O) F n).hom.app X y) :=
  rfl

/-- The elements of the relation attached to a section of the sheaf of `n`-term relations are
the images of its underlying section of `Oⁿ ⨯ Fⁿ` under the element projections. -/
@[simp]
lemma relationSheafSectionsEquiv_elts (X : Cᵒᵖ)
    (y : (relationSheaf (DCAG.commRingSheafToRingSheaf O) F n).obj.obj X) (i : Fin n) :
    (relationSheafSectionsEquiv O F n X y).elts i =
      (sectionsFunctor J X).map (relationElt (DCAG.commRingSheafToRingSheaf O) F n i)
        ((relationIota (DCAG.commRingSheafToRingSheaf O) F n).hom.app X y) :=
  rfl

/-- The sheaf of relations between `n` sections of `F` is isomorphic to the presheaf of the
relations over each object. -/
def relationSheafIso :
    (DCAG.Sheaves.RelationSheaf.relationSheaf
        (DCAG.commRingSheafToRingSheaf O) F n).obj ≅
      DCAG.SheafOfModules.relationPresheaf O F n :=
  NatIso.ofComponents (fun X => (relationSheafSectionsEquiv O F n X).toIso) (by
    intro X Y g
    apply TypeCat.homEquiv.injective
    funext y
    change relationSheafSectionsEquiv O F n Y
        ((relationSheaf (DCAG.commRingSheafToRingSheaf O) F n).obj.map g y) =
      DCAG.SheafOfModules.relationRestrict O F g (relationSheafSectionsEquiv O F n X y)
    refine DCAG.SheafOfModules.RelationData.ext (funext fun i => ?_) (funext fun i => ?_)
    · refine (congrArg (fun z => (sectionsFunctor J Y).map
          (relationCoeff (DCAG.commRingSheafToRingSheaf O) F n i) z)
        (NatTrans.naturality_apply (relationIota (DCAG.commRingSheafToRingSheaf O) F n).hom
          g y)).trans ?_
      exact map_relationCoeff_obj_map (DCAG.commRingSheafToRingSheaf O) F n g i _
    · refine (congrArg (fun z => (sectionsFunctor J Y).map
          (relationElt (DCAG.commRingSheafToRingSheaf O) F n i) z)
        (NatTrans.naturality_apply (relationIota (DCAG.commRingSheafToRingSheaf O) F n).hom
          g y)).trans ?_
      exact map_relationElt_obj_map (DCAG.commRingSheafToRingSheaf O) F n g i _)

end Comparison

end DCAG.Sheaves.RelationSheaf

end

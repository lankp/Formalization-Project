/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Coproducts of K-projective complexes

A degreewise coproduct of K-projective cochain complexes over an abelian category is
K-projective, and it is a coproduct both in the homotopy category and in the derived category.
No exactness of coproducts in the abelian category is used: a null-homotopy out of a degreewise
coproduct is assembled from null-homotopies on the summands.  Consequently a family of objects
of the derived category that have K-projective resolutions has a coproduct.

## Main definitions

* `CochainComplex.coproductCocone`: the degreewise coproduct of a family of cochain complexes.
* `DerivedCategory.KProjectiveResolution`: a K-projective complex with an isomorphism of its
  image in the derived category with a given object.

## Main results

* `Homotopy.ofCoproduct`: a homotopy out of a degreewise coproduct from homotopies on the
  summands.
* `CochainComplex.instIsKProjectivePtCoproductCocone`: coproducts of K-projective complexes are
  K-projective.
* `HomotopyCategory.isColimitCoproductCofan`: the degreewise coproduct is a coproduct in the
  homotopy category.
* `DerivedCategory.isColimitCoproductCofan`: for K-projective complexes it is a coproduct in the
  derived category.
* `DerivedCategory.hasCoproduct_of_kProjectiveResolution`: a family of objects with K-projective
  resolutions has a coproduct in the derived category.
-/

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [Abelian C]
variable {ι : Type*} (K : ι → CochainComplex C ℤ)
variable [HasCoproductsOfShape ι C]

namespace CochainComplex

/-- The explicit degreewise coproduct complex. Its terms are literally the
chosen coproducts of the terms of the `K i`. -/
noncomputable abbrev coproductCocone : Cocone (Discrete.functor K) :=
  HomologicalComplex.coconeOfHasColimitEval (Discrete.functor K)

/-- It is a coproduct cocone in the category of complexes. -/
noncomputable def isColimitCoproductCocone : IsColimit (coproductCocone K) :=
  HomologicalComplex.isColimitCoconeOfHasColimitEval (Discrete.functor K)

end CochainComplex

namespace Homotopy

/-- Assemble the components of homotopies on summands. -/
noncomputable abbrev coproductHom {L : CochainComplex C ℤ}
    (f : (CochainComplex.coproductCocone K).pt ⟶ L)
    (h : ∀ i : ι, Homotopy ((CochainComplex.coproductCocone K).ι.app ⟨i⟩ ≫ f) 0)
    (n m : ℤ) : (CochainComplex.coproductCocone K).pt.X n ⟶ L.X m :=
  colimit.desc (Discrete.functor K ⋙ HomologicalComplex.eval C (.up ℤ) n)
    (Cocone.mk (L.X m) (Discrete.natTrans fun i ↦
      (h i.as).hom n m))

variable {L : CochainComplex C ℤ} {f : (CochainComplex.coproductCocone K).pt ⟶ L}
  {h : ∀ i : ι, Homotopy ((CochainComplex.coproductCocone K).ι.app ⟨i⟩ ≫ f) 0}

lemma ι_coproductHom (i : Discrete ι) :
    (fun n m ↦ ((CochainComplex.coproductCocone K).ι.app i).f n ≫ coproductHom K f h n m) =
      (h i.as).hom := by
  funext n m
  exact colimit.ι_desc _ i

lemma coproductHom_eq_zero (n m : ℤ) (hnm : ¬ (ComplexShape.up ℤ).Rel m n) :
    coproductHom K f h n m = 0 := by
  apply colimit.hom_ext
  intro i
  rw [show colimit.ι (Discrete.functor K ⋙ HomologicalComplex.eval C (.up ℤ) n) i ≫
      coproductHom K f h n m = (h i.as).hom n m from colimit.ι_desc _ i,
    (h i.as).zero n m hnm]
  exact comp_zero.symm

lemma coproductHom_comm (n : ℤ) :
    f.f n = dNext n (coproductHom K f h) + prevD n (coproductHom K f h) := by
  apply colimit.hom_ext
  intro i
  change ((CochainComplex.coproductCocone K).ι.app i).f n ≫ f.f n =
    ((CochainComplex.coproductCocone K).ι.app i).f n ≫
      (dNext n (coproductHom K f h) + prevD n (coproductHom K f h))
  rw [Preadditive.comp_add, ← dNext_comp_left, ← prevD_comp_left,
    ι_coproductHom]
  simpa using (h i.as).comm n

/-- A homotopy out of a degreewise coproduct can be assembled from homotopies
of its restrictions to the summands. -/
noncomputable def ofCoproduct
    {L : CochainComplex C ℤ} (f : (CochainComplex.coproductCocone K).pt ⟶ L)
    (h : ∀ i : ι, Homotopy ((CochainComplex.coproductCocone K).ι.app ⟨i⟩ ≫ f) 0) :
    Homotopy f 0 where
  hom := coproductHom K f h
  zero := coproductHom_eq_zero K
  comm n := by simpa using coproductHom_comm K (f := f) (h := h) n

end Homotopy

namespace CochainComplex

/-- K-projective complexes are closed under arbitrary small coproducts, formed
degreewise. This does not assume AB4: null-homotopies, not acyclicity of a
coproduct of acyclic complexes, are assembled on the summands. -/
noncomputable instance instIsKProjectivePtCoproductCocone [∀ i, (K i).IsKProjective] :
    (coproductCocone K).pt.IsKProjective where
  nonempty_homotopy_zero f hL := ⟨Homotopy.ofCoproduct K f fun i ↦ by
    letI : ((Discrete.functor K).obj ⟨i⟩).IsKProjective :=
      inferInstanceAs (K i).IsKProjective
    exact CochainComplex.IsKProjective.homotopyZero
      ((coproductCocone K).ι.app ⟨i⟩ ≫ f) hL⟩

end CochainComplex

namespace HomotopyCategory

/-- The same degreewise coproduct, viewed in the homotopy category. -/
noncomputable abbrev coproductCofan :
    Cofan (fun i ↦ (HomotopyCategory.quotient C (.up ℤ)).obj (K i)) :=
  Cofan.mk ((HomotopyCategory.quotient C (.up ℤ)).obj (CochainComplex.coproductCocone K).pt)
    (fun i ↦ (HomotopyCategory.quotient C (.up ℤ)).map
      ((CochainComplex.coproductCocone K).ι.app ⟨i⟩))

/-- A representative of the canonical map from the degreewise coproduct to an
arbitrary cocone in the homotopy category. -/
noncomputable def coproductDescHom
    (t : Cofan (fun i ↦ (HomotopyCategory.quotient C (.up ℤ)).obj (K i))) :
    (CochainComplex.coproductCocone K).pt ⟶ t.pt.as :=
  (CochainComplex.isColimitCoproductCocone K).desc
    (Cofan.mk t.pt.as (fun i ↦ (t.inj i).out))

@[simp]
lemma coproductDescHom_fac
    (t : Cofan (fun i ↦ (HomotopyCategory.quotient C (.up ℤ)).obj (K i))) (i : ι) :
    (CochainComplex.coproductCocone K).ι.app ⟨i⟩ ≫ coproductDescHom K t = (t.inj i).out :=
  (CochainComplex.isColimitCoproductCocone K).fac _ ⟨i⟩

/-- The canonical descent map in the homotopy category. -/
noncomputable def coproductDesc
    (t : Cofan (fun i ↦ (HomotopyCategory.quotient C (.up ℤ)).obj (K i))) :
    (coproductCofan K).pt ⟶ t.pt :=
  (HomotopyCategory.quotient C (.up ℤ)).map (coproductDescHom K t)

lemma coproductDesc_fac
    (t : Cofan (fun i ↦ (HomotopyCategory.quotient C (.up ℤ)).obj (K i))) (i : ι) :
    (coproductCofan K).inj i ≫ coproductDesc K t = t.inj i := by
  change (HomotopyCategory.quotient C (.up ℤ)).map
      ((CochainComplex.coproductCocone K).ι.app ⟨i⟩) ≫
    (HomotopyCategory.quotient C (.up ℤ)).map (coproductDescHom K t) = _
  rw [← Functor.map_comp, coproductDescHom_fac]
  exact HomotopyCategory.quotient_map_out _

/-- The degreewise coproduct of complexes is a coproduct in the homotopy
category. Existence is immediate; uniqueness uses the coproduct homotopy
assembled above. -/
noncomputable def isColimitCoproductCofan :
    IsColimit (coproductCofan K) := by
  refine Cofan.IsColimit.mk _ (coproductDesc K) (coproductDesc_fac K) ?_
  intro t m hm
  let q := HomotopyCategory.quotient C (.up ℤ)
  let d := coproductDescHom K t
  let m₀ : (CochainComplex.coproductCocone K).pt ⟶ t.pt.as := m.out
  have hm₀ : q.map m₀ = m := HomotopyCategory.quotient_map_out m
  have hlocal (i : ι) : Homotopy ((CochainComplex.coproductCocone K).ι.app ⟨i⟩ ≫ (m₀ - d)) 0 := by
    have heq : q.map ((CochainComplex.coproductCocone K).ι.app ⟨i⟩ ≫ m₀) =
        q.map ((CochainComplex.coproductCocone K).ι.app ⟨i⟩ ≫ d) := by
      dsimp [q, d]
      rw [Functor.map_comp, Functor.map_comp]
      change (coproductCofan K).inj i ≫ q.map m₀ =
        (coproductCofan K).inj i ≫ coproductDesc K t
      rw [hm₀]
      exact (hm i).trans (coproductDesc_fac K t i).symm
    simpa only [Preadditive.comp_sub] using
      (Homotopy.equivSubZero (HomotopyCategory.homotopyOfEq _ _ heq))
  have hz : Homotopy (m₀ - d) 0 := Homotopy.ofCoproduct K (m₀ - d) hlocal
  rw [← hm₀]
  change q.map m₀ = q.map d
  exact HomotopyCategory.eq_of_homotopy _ _ (Homotopy.equivSubZero.symm hz)

end HomotopyCategory

namespace DerivedCategory

variable [HasDerivedCategory C]

/-- The action on Hom sets induced by `Qh`, conjugated by the canonical
`quotient ⋙ Qh ≅ Q` isomorphisms. Unlike `Qh.map`, this lands directly in Homs
between `DerivedCategory.Q`-images. -/
noncomputable def homOfHomotopyHom (K L : CochainComplex C ℤ)
    (f : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj L) :
    DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L :=
  (DerivedCategory.quotientCompQhIso C).inv.app K ≫
    DerivedCategory.Qh.map f ≫ (DerivedCategory.quotientCompQhIso C).hom.app L

@[simp]
lemma homOfHomotopyHom_quotient_map {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    homOfHomotopyHom K L ((HomotopyCategory.quotient C (.up ℤ)).map f) =
      DerivedCategory.Q.map f := by
  rw [homOfHomotopyHom, ← Category.assoc,
    ← DerivedCategory.quotientCompQhIso_inv_naturality, Category.assoc]
  simp

@[simp]
lemma homOfHomotopyHom_comp {K L M : CochainComplex C ℤ}
    (f : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj L)
    (g : (HomotopyCategory.quotient C (.up ℤ)).obj L ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj M) :
    homOfHomotopyHom K M (f ≫ g) = homOfHomotopyHom K L f ≫ homOfHomotopyHom L M g := by
  simp [homOfHomotopyHom, Category.assoc]

/-- For a K-projective source, derived Homs between `Q`-images are exactly
homotopy classes of chain maps. -/
noncomputable def homEquivOfIsKProjective (K L : CochainComplex C ℤ)
    [K.IsKProjective] :
    ((HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj L) ≃
    (DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :=
  (Equiv.ofBijective DerivedCategory.Qh.map
    (CochainComplex.IsKProjective.Qh_map_bijective K _)).trans
  (Iso.homCongr ((DerivedCategory.quotientCompQhIso C).app K)
    ((DerivedCategory.quotientCompQhIso C).app L))

@[simp]
lemma homEquivOfIsKProjective_apply (K L : CochainComplex C ℤ) [K.IsKProjective]
    (f : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj L) :
    homEquivOfIsKProjective K L f = homOfHomotopyHom K L f := rfl

variable [∀ i, (K i).IsKProjective]

/-- The candidate coproduct cocone of `Q`-images of K-projective complexes. -/
noncomputable abbrev coproductCofan :
    Cofan (fun i ↦ DerivedCategory.Q.obj (K i)) :=
  Cofan.mk (DerivedCategory.Q.obj (CochainComplex.coproductCocone K).pt)
    (fun i ↦ DerivedCategory.Q.map ((CochainComplex.coproductCocone K).ι.app ⟨i⟩))

/-- Lift the legs of an arbitrary derived cocone to the homotopy category. -/
noncomputable def homotopyCofan (t : Cofan (fun i ↦ DerivedCategory.Q.obj (K i))) :
    Cofan (fun i ↦ (HomotopyCategory.quotient C (.up ℤ)).obj (K i)) :=
  Cofan.mk ((HomotopyCategory.quotient C (.up ℤ)).obj
    (DerivedCategory.Q.objPreimage t.pt)) (fun i ↦
      (homEquivOfIsKProjective (K i) (DerivedCategory.Q.objPreimage t.pt)).symm
        (t.inj i ≫ (DerivedCategory.Q.objObjPreimageIso t.pt).inv))

/-- Descent for K-projective families in the derived category. -/
noncomputable def coproductDesc
    (t : Cofan (fun i ↦ DerivedCategory.Q.obj (K i))) :
    (coproductCofan K).pt ⟶ t.pt :=
  homEquivOfIsKProjective (CochainComplex.coproductCocone K).pt
      (DerivedCategory.Q.objPreimage t.pt)
      ((HomotopyCategory.isColimitCoproductCofan K).desc (homotopyCofan K t)) ≫
    (DerivedCategory.Q.objObjPreimageIso t.pt).hom

lemma coproductDesc_fac
    (t : Cofan (fun i ↦ DerivedCategory.Q.obj (K i))) (i : ι) :
    (coproductCofan K).inj i ≫ coproductDesc K t = t.inj i := by
  let L := DerivedCategory.Q.objPreimage t.pt
  let e := DerivedCategory.Q.objObjPreimageIso t.pt
  let f : K i ⟶ (CochainComplex.coproductCocone K).pt :=
    (CochainComplex.coproductCocone K).ι.app ⟨i⟩
  let d : (HomotopyCategory.quotient C (.up ℤ)).obj (CochainComplex.coproductCocone K).pt ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj L :=
    (HomotopyCategory.isColimitCoproductCofan K).desc (homotopyCofan K t)
  change DerivedCategory.Q.map f ≫
      homOfHomotopyHom (CochainComplex.coproductCocone K).pt L d ≫ e.hom =
    t.inj i
  rw [← homOfHomotopyHom_quotient_map, ← Category.assoc, ← homOfHomotopyHom_comp]
  have hfac : (HomotopyCategory.quotient C (.up ℤ)).map f ≫ d =
      (homotopyCofan K t).inj i :=
    (HomotopyCategory.isColimitCoproductCofan K).fac (homotopyCofan K t) ⟨i⟩
  rw [hfac]
  dsimp [homotopyCofan]
  rw [← homEquivOfIsKProjective_apply, Equiv.apply_symm_apply]
  simp [L, e, Category.assoc]

/-- A family of `Q`-images of K-projective complexes has the degreewise
coproduct of its representatives as a derived coproduct. The target in the
universal property is completely arbitrary. -/
noncomputable def isColimitCoproductCofan : IsColimit (coproductCofan K) := by
  refine Cofan.IsColimit.mk _ (coproductDesc K) (coproductDesc_fac K) ?_
  intro t m hm
  let L := DerivedCategory.Q.objPreimage t.pt
  let e := DerivedCategory.Q.objObjPreimageIso t.pt
  let E := homEquivOfIsKProjective (CochainComplex.coproductCocone K).pt L
  let M : (HomotopyCategory.quotient C (.up ℤ)).obj (CochainComplex.coproductCocone K).pt ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj L := E.symm (m ≫ e.inv)
  let d : (HomotopyCategory.quotient C (.up ℤ)).obj (CochainComplex.coproductCocone K).pt ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj L :=
    (HomotopyCategory.isColimitCoproductCofan K).desc (homotopyCofan K t)
  have hM (i : ι) :
      (HomotopyCategory.quotient C (.up ℤ)).map ((CochainComplex.coproductCocone K).ι.app ⟨i⟩) ≫ M =
        (homotopyCofan K t).inj i := by
    apply (homEquivOfIsKProjective (K i) L).injective
    rw [show (homotopyCofan K t).inj i =
      (homEquivOfIsKProjective (K i) L).symm (t.inj i ≫ e.inv) from rfl,
      Equiv.apply_symm_apply, homEquivOfIsKProjective_apply]
    change homOfHomotopyHom (K i) L
      ((HomotopyCategory.quotient C (.up ℤ)).map
        ((CochainComplex.coproductCocone K).ι.app ⟨i⟩) ≫ M) = t.inj i ≫ e.inv
    rw [homOfHomotopyHom_comp, homOfHomotopyHom_quotient_map]
    have hEM : homOfHomotopyHom (CochainComplex.coproductCocone K).pt L M = m ≫ e.inv := by
      change homEquivOfIsKProjective (CochainComplex.coproductCocone K).pt L M = m ≫ e.inv
      exact E.apply_symm_apply _
    change DerivedCategory.Q.map ((CochainComplex.coproductCocone K).ι.app ⟨i⟩) ≫
      homOfHomotopyHom (CochainComplex.coproductCocone K).pt L M = t.inj i ≫ e.inv
    rw [hEM]
    have hmi := hm i
    change DerivedCategory.Q.map ((CochainComplex.coproductCocone K).ι.app ⟨i⟩) ≫ m = t.inj i at hmi
    dsimp [L, e]
    rw [← Category.assoc, hmi]
  have hMd : M = d := by
    apply (HomotopyCategory.isColimitCoproductCofan K).uniq (homotopyCofan K t) M
    intro j
    exact hM j.as
  have heq : m ≫ e.inv = E d := by
    calc
      m ≫ e.inv = E (E.symm (m ≫ e.inv)) := (E.apply_symm_apply _).symm
      _ = E M := rfl
      _ = E d := congrArg E hMd
  rw [← cancel_mono e.inv, heq]
  simp [coproductDesc, E, d, L, e, Category.assoc]

/-- In particular, the full subcategory spanned by `Q`-images of K-projective
complexes has coproducts on every fixed index type, computed degreewise. -/
theorem hasCoproduct_Q_obj_of_isKProjective :
    HasCoproduct (fun i ↦ DerivedCategory.Q.obj (K i)) :=
  ⟨⟨⟨coproductCofan K, isColimitCoproductCofan K⟩⟩⟩

/-- A K-projective resolution of a derived object, including the comparison
isomorphism. This is data, not an axiom asserting derived coproducts. -/
structure KProjectiveResolution (X : DerivedCategory C) where
  /-- The K-projective complex. -/
  complex : CochainComplex C ℤ
  /-- The complex is K-projective. -/
  isKProjective : complex.IsKProjective
  /-- The isomorphism of its image in the derived category with `X`. -/
  iso : DerivedCategory.Q.obj complex ≅ X

/-- Transport the explicit coproduct to an arbitrary family whose members have
K-projective resolutions. -/
theorem hasCoproduct_of_kProjectiveResolution
    (X : ι → DerivedCategory C) (R : ∀ i, KProjectiveResolution (X i)) :
    HasCoproduct X := by
  let _ : ∀ i, (R i).complex.IsKProjective := fun i ↦ (R i).isKProjective
  let _ : HasCoproduct (fun i ↦ DerivedCategory.Q.obj (R i).complex) :=
    hasCoproduct_Q_obj_of_isKProjective (fun i ↦ (R i).complex)
  exact hasCoproduct_of_equiv_of_iso (fun i ↦ DerivedCategory.Q.obj (R i).complex) X
    (Equiv.refl ι) (fun i ↦ (R i).iso.symm)

end DerivedCategory

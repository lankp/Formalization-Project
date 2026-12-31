/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FactorizationSheafSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FactorizationToRelation
public import Preliminaries.ModulesOnSites.Sheaf.RelationSheafSections

/-!
# The sections of the sheaf of factorizations

Let `F` be a sheaf of modules on a ringed site.

## Main definitions

* `DCAG.Sheaves.RelationSheaf.factorizationSheafSectionsEquiv`: the sections of the sheaf of
  factorizations through a free module of rank `l` are the factorization data
  `DCAG.SheafOfModules.FactorizationData`.

## References

* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Sheaf CategoryTheory.Functor

universe w v u

namespace DCAG.Sheaves.RelationSheaf

/-! ### The element calculus of the factorization ambient -/

section Ambient

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{w} R) (n l : ℕ) (X : Cᵒᵖ)

/-- The section of `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)` over `X` with prescribed coefficients, generators and matrix.
-/
def factorizationAmbientMk (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (t : Fin l → (sectionsFunctor J X).obj (moduleSheaf R M))
    (B : Fin l → Fin n → (sectionsFunctor J X).obj (ringSheaf R)) :
    (sectionsFunctor J X).obj (factorizationAmbient R M n l) :=
  prodObjMk (P := sectionsFunctor.{w} J X)
    (A := ∏ᶜ fun _ : Fin n => ringSheaf R)
    (B := (∏ᶜ fun _ : Fin l => moduleSheaf R M) ⨯
      (∏ᶜ fun _ : Fin l => ∏ᶜ fun _ : Fin n => ringSheaf R))
    (piObjMk (P := sectionsFunctor.{w} J X) (A := fun _ : Fin n => ringSheaf R) a)
    (prodObjMk (P := sectionsFunctor.{w} J X)
      (A := ∏ᶜ fun _ : Fin l => moduleSheaf R M)
      (B := ∏ᶜ fun _ : Fin l => ∏ᶜ fun _ : Fin n => ringSheaf R)
      (piObjMk (P := sectionsFunctor.{w} J X) (A := fun _ : Fin l => moduleSheaf R M) t)
      (piObjMk (P := sectionsFunctor.{w} J X)
        (A := fun _ : Fin l => ∏ᶜ fun _ : Fin n => ringSheaf R)
        fun k => piObjMk (P := sectionsFunctor.{w} J X)
          (A := fun _ : Fin n => ringSheaf R) (B k)))

/-- The `i`-th coefficient of `factorizationAmbientMk a t B` is `a i`. -/
@[simp]
lemma map_factorizationCoeff_factorizationAmbientMk
    (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (t : Fin l → (sectionsFunctor J X).obj (moduleSheaf R M))
    (B : Fin l → Fin n → (sectionsFunctor J X).obj (ringSheaf R)) (i : Fin n) :
    (sectionsFunctor J X).map (factorizationCoeff R M n l i)
        (factorizationAmbientMk R M n l X a t B) = a i := by
  rw [factorizationCoeff, Functor.map_comp_apply, factorizationAmbientMk, map_fst_prodObjMk,
    map_piπ_piObjMk]

/-- The `k`-th generator of `factorizationAmbientMk a t B` is `t k`. -/
@[simp]
lemma map_factorizationGen_factorizationAmbientMk
    (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (t : Fin l → (sectionsFunctor J X).obj (moduleSheaf R M))
    (B : Fin l → Fin n → (sectionsFunctor J X).obj (ringSheaf R)) (k : Fin l) :
    (sectionsFunctor J X).map (factorizationGen R M n l k)
        (factorizationAmbientMk R M n l X a t B) = t k := by
  rw [factorizationGen, Functor.map_comp_apply, Functor.map_comp_apply, factorizationAmbientMk,
    map_snd_prodObjMk, map_fst_prodObjMk, map_piπ_piObjMk]

/-- The `(k, i)`-th matrix entry of `factorizationAmbientMk a t B` is `B k i`. -/
@[simp]
lemma map_factorizationMatrix_factorizationAmbientMk
    (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (t : Fin l → (sectionsFunctor J X).obj (moduleSheaf R M))
    (B : Fin l → Fin n → (sectionsFunctor J X).obj (ringSheaf R)) (k : Fin l) (i : Fin n) :
    (sectionsFunctor J X).map (factorizationMatrix R M n l k i)
        (factorizationAmbientMk R M n l X a t B) = B k i := by
  rw [factorizationMatrix, Functor.map_comp_apply, Functor.map_comp_apply,
    Functor.map_comp_apply, factorizationAmbientMk, map_snd_prodObjMk, map_snd_prodObjMk,
    map_piπ_piObjMk, map_piπ_piObjMk]

/-- Two sections of `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)` with the same coefficients, the same generators and the
same matrix agree. -/
lemma factorizationAmbient_ext
    {p q : (sectionsFunctor J X).obj (factorizationAmbient R M n l)}
    (hc : ∀ i : Fin n, (sectionsFunctor J X).map (factorizationCoeff R M n l i) p =
      (sectionsFunctor J X).map (factorizationCoeff R M n l i) q)
    (hg : ∀ k : Fin l, (sectionsFunctor J X).map (factorizationGen R M n l k) p =
      (sectionsFunctor J X).map (factorizationGen R M n l k) q)
    (hm : ∀ (k : Fin l) (i : Fin n),
      (sectionsFunctor J X).map (factorizationMatrix R M n l k i) p =
        (sectionsFunctor J X).map (factorizationMatrix R M n l k i) q) :
    p = q := by
  refine prodObjMk_ext (piObjMk_ext fun i => ?_)
    (prodObjMk_ext (piObjMk_ext fun k => ?_) (piObjMk_ext fun k => piObjMk_ext fun i => ?_))
  · have h := hc i
    simp only [factorizationCoeff, Functor.map_comp_apply] at h
    exact h
  · have h := hg k
    simp only [factorizationGen, Functor.map_comp_apply] at h
    exact h
  · have h := hm k i
    simp only [factorizationMatrix, Functor.map_comp_apply] at h
    exact h

/-- Every section of `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)` is `factorizationAmbientMk` of its coefficients, its
generators and its matrix. -/
@[simp]
lemma factorizationAmbientMk_components
    (p : (sectionsFunctor J X).obj (factorizationAmbient R M n l)) :
    factorizationAmbientMk R M n l X
        (fun i => (sectionsFunctor J X).map (factorizationCoeff R M n l i) p)
        (fun k => (sectionsFunctor J X).map (factorizationGen R M n l k) p)
        (fun k i => (sectionsFunctor J X).map (factorizationMatrix R M n l k i) p) = p :=
  factorizationAmbient_ext R M n l X
    (fun i => map_factorizationCoeff_factorizationAmbientMk R M n l X _ _ _ i)
    (fun k => map_factorizationGen_factorizationAmbientMk R M n l X _ _ _ k)
    (fun k i => map_factorizationMatrix_factorizationAmbientMk R M n l X _ _ _ k i)

/-- The `k`-th row of `factorizationAmbientMk a t B` is `∑ᵢ Bₖᵢ aᵢ`. -/
lemma map_factorizationRow_factorizationAmbientMk
    (a : Fin n → (sectionsFunctor J X).obj (ringSheaf R))
    (t : Fin l → (sectionsFunctor J X).obj (moduleSheaf R M))
    (B : Fin l → Fin n → (sectionsFunctor J X).obj (ringSheaf R)) (k : Fin l) :
    (sectionsFunctor J X).map (factorizationRow R M n l k)
        (factorizationAmbientMk R M n l X a t B) = ∑ i : Fin n, B k i * a i := by
  rw [sections_factorizationRow]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_factorizationMatrix_factorizationAmbientMk,
      map_factorizationCoeff_factorizationAmbientMk]

/-- The `k`-th component in `Rˡ` of the value of the matrix condition at a section of
`Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)` is the value of the `k`-th row at that section. -/
lemma map_piπ_map_factorizationContract (k : Fin l)
    (p : (sectionsFunctor J X).obj (factorizationAmbient R M n l)) :
    (sectionsFunctor J X).map (Limits.Pi.π (fun _ : Fin l => ringSheaf R) k)
        ((sectionsFunctor J X).map (factorizationContract R M n l) p) =
      (sectionsFunctor J X).map (factorizationRow R M n l k) p :=
  (Functor.map_comp_apply (sectionsFunctor J X) (factorizationContract R M n l)
      (Limits.Pi.π (fun _ : Fin l => ringSheaf R) k) p).symm.trans
    (congrArg (fun m => (sectionsFunctor J X).map m p)
      (Limits.Pi.lift_comp_π (factorizationRow R M n l) k))

/-- The `k`-th component in `Rˡ` of the value of the zero morphism at a section of
`Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)` is zero. -/
lemma map_piπ_map_factorizationZero (k : Fin l)
    (p : (sectionsFunctor J X).obj (factorizationAmbient R M n l)) :
    (sectionsFunctor J X).map (Limits.Pi.π (fun _ : Fin l => ringSheaf R) k)
        ((sectionsFunctor J X).map (factorizationZero R M n l) p) = 0 :=
  ((Functor.map_comp_apply (sectionsFunctor J X) (factorizationZero R M n l)
        (Limits.Pi.π (fun _ : Fin l => ringSheaf R) k) p).symm.trans
      (congrArg (fun m => (sectionsFunctor J X).map m p)
        (Limits.Pi.lift_comp_π
          (fun _ : Fin l => (0 : factorizationAmbient R M n l ⟶ ringSheaf R)) k))).trans
    (sectionsFunctor_map_hom_ringZero X p)

/-- The equalizer condition, on a section, is the vanishing of the `l` rows. -/
lemma sections_factorizationContract_eq_iff
    (p : (sectionsFunctor J X).obj (factorizationAmbient R M n l)) :
    (sectionsFunctor J X).map (factorizationContract R M n l) p =
        (sectionsFunctor J X).map (factorizationZero R M n l) p ↔
      ∀ k : Fin l, (sectionsFunctor J X).map (factorizationRow R M n l k) p = 0 := by
  constructor
  · intro h k
    refine (map_piπ_map_factorizationContract R M n l X k p).symm.trans ?_
    refine Eq.trans (congrArg (fun z => (sectionsFunctor J X).map
      (Limits.Pi.π (fun _ : Fin l => ringSheaf R) k) z) h) ?_
    exact map_piπ_map_factorizationZero R M n l X k p
  · intro h
    refine piObjMk_ext fun k => ?_
    refine (map_piπ_map_factorizationContract R M n l X k p).trans ?_
    exact (h k).trans (map_piπ_map_factorizationZero R M n l X k p).symm

/-- The matrix condition does hold for the coefficients and the matrix of a section of the sheaf of
rank-`l` factorizations. -/
lemma sum_mul_factorizationIota_eq_zero (y : (factorizationSheaf R M n l).obj.obj X)
    (k : Fin l) :
    ∑ i : Fin n, (sectionsFunctor J X).map (factorizationMatrix R M n l k i)
          ((factorizationIota R M n l).hom.app X y) *
        (sectionsFunctor J X).map (factorizationCoeff R M n l i)
          ((factorizationIota R M n l).hom.app X y) = 0 := by
  refine (sections_factorizationRow R M n l X k _).symm.trans ?_
  refine (Functor.map_comp_apply (sectionsFunctor J X) (factorizationIota R M n l)
      (factorizationRow R M n l k) y).symm.trans ?_
  refine Eq.trans (congrArg (fun m => (sectionsFunctor J X).map m y)
    (factorizationIota_comp_factorizationRow R M n l k)) ?_
  exact sectionsFunctor_map_hom_ringZero X y

end Ambient

/-! ### The sections of the sheaf of factorizations -/

section Comparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The section of the sheaf of rank-`l` factorizations given by factorization data. -/
def factorizationSheafSectionOfData (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) (n l : ℕ) (X : Cᵒᵖ)
    (d : DCAG.SheafOfModules.FactorizationData O F X n l) :
    (factorizationSheaf (DCAG.commRingSheafToRingSheaf O) F n l).obj.obj X :=
  (DCAG.Sheaves.TypeSheaf.equalizerSectionsEquiv
      (factorizationContract (DCAG.commRingSheafToRingSheaf O) F n l)
      (factorizationZero (DCAG.commRingSheafToRingSheaf O) F n l) X).symm
    ⟨factorizationAmbientMk (DCAG.commRingSheafToRingSheaf O) F n l X
        d.coeffs d.gens d.matrix,
      (sections_factorizationContract_eq_iff (DCAG.commRingSheafToRingSheaf O) F n l X _).2
        fun k => (map_factorizationRow_factorizationAmbientMk
          (DCAG.commRingSheafToRingSheaf O) F n l X d.coeffs d.gens d.matrix k).trans
          (d.matrix_coeffs k)⟩

/-- The components of the section given by factorization data. -/
private lemma factorizationIota_app_sectionOfData (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) (n l : ℕ) (X : Cᵒᵖ)
    (d : DCAG.SheafOfModules.FactorizationData O F X n l) :
    (factorizationIota (DCAG.commRingSheafToRingSheaf O) F n l).hom.app X
        (factorizationSheafSectionOfData O F n l X d) =
      factorizationAmbientMk (DCAG.commRingSheafToRingSheaf O) F n l X
        d.coeffs d.gens d.matrix :=
  DCAG.Sheaves.TypeSheaf.equalizerSectionsEquiv_symm_apply
    (factorizationContract (DCAG.commRingSheafToRingSheaf O) F n l)
    (factorizationZero (DCAG.commRingSheafToRingSheaf O) F n l) X _

/-- The sections over `X` of the sheaf of rank-`l` factorizations of `n` sections are the rank-`l`
factorization data over `X`. -/
def factorizationSheafSectionsEquiv (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) (n l : ℕ) (X : Cᵒᵖ) :
    (DCAG.Sheaves.RelationSheaf.factorizationSheaf
        (DCAG.commRingSheafToRingSheaf O) F n l).obj.obj X ≃
      DCAG.SheafOfModules.FactorizationData O F X n l where
  toFun y :=
    { coeffs := fun i => (sectionsFunctor J X).map
        (factorizationCoeff (DCAG.commRingSheafToRingSheaf O) F n l i)
        ((factorizationIota (DCAG.commRingSheafToRingSheaf O) F n l).hom.app X y)
      gens := fun k => (sectionsFunctor J X).map
        (factorizationGen (DCAG.commRingSheafToRingSheaf O) F n l k)
        ((factorizationIota (DCAG.commRingSheafToRingSheaf O) F n l).hom.app X y)
      matrix := fun k i => (sectionsFunctor J X).map
        (factorizationMatrix (DCAG.commRingSheafToRingSheaf O) F n l k i)
        ((factorizationIota (DCAG.commRingSheafToRingSheaf O) F n l).hom.app X y)
      matrix_coeffs := fun k => sum_mul_factorizationIota_eq_zero
        (DCAG.commRingSheafToRingSheaf O) F n l X y k }
  invFun d := factorizationSheafSectionOfData O F n l X d
  left_inv y :=
    (Equiv.symm_apply_eq _).2 (Subtype.ext
      (factorizationAmbientMk_components (DCAG.commRingSheafToRingSheaf O) F n l X
        ((factorizationIota (DCAG.commRingSheafToRingSheaf O) F n l).hom.app X y)))
  right_inv d := by
    have h := factorizationIota_app_sectionOfData O F n l X d
    exact DCAG.SheafOfModules.FactorizationData.ext
      (funext fun i => (congrArg _ h).trans
        (map_factorizationCoeff_factorizationAmbientMk _ F n l X _ _ _ i))
      (funext fun k => (congrArg _ h).trans
        (map_factorizationGen_factorizationAmbientMk _ F n l X _ _ _ k))
      (funext fun k => funext fun i => (congrArg _ h).trans
        (map_factorizationMatrix_factorizationAmbientMk _ F n l X _ _ _ k i))

variable (O : Sheaf J CommRingCat.{w})
  (F : _root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) (n l : ℕ)

/-- The coefficients of the factorization attached to a section of the sheaf of rank-`l`
factorizations are the images of its underlying section of `Oⁿ ⨯ (Fˡ ⨯ (Oⁿ)ˡ)` under the
coefficient projections. -/
@[simp]
lemma factorizationSheafSectionsEquiv_coeffs (X : Cᵒᵖ)
    (y : (factorizationSheaf (DCAG.commRingSheafToRingSheaf O) F n l).obj.obj X) (i : Fin n) :
    (factorizationSheafSectionsEquiv O F n l X y).coeffs i =
      (sectionsFunctor J X).map
        (factorizationCoeff (DCAG.commRingSheafToRingSheaf O) F n l i)
        ((factorizationIota (DCAG.commRingSheafToRingSheaf O) F n l).hom.app X y) :=
  rfl

/-- The generators of the factorization attached to a section of the sheaf of rank-`l`
factorizations are the images of its underlying section of `Oⁿ ⨯ (Fˡ ⨯ (Oⁿ)ˡ)` under the
generator projections. -/
@[simp]
lemma factorizationSheafSectionsEquiv_gens (X : Cᵒᵖ)
    (y : (factorizationSheaf (DCAG.commRingSheafToRingSheaf O) F n l).obj.obj X) (k : Fin l) :
    (factorizationSheafSectionsEquiv O F n l X y).gens k =
      (sectionsFunctor J X).map
        (factorizationGen (DCAG.commRingSheafToRingSheaf O) F n l k)
        ((factorizationIota (DCAG.commRingSheafToRingSheaf O) F n l).hom.app X y) :=
  rfl

/-- The matrix of the factorization attached to a section of the sheaf of rank-`l` factorizations
is the image of its underlying section of `Oⁿ ⨯ (Fˡ ⨯ (Oⁿ)ˡ)` under the matrix projections. -/
@[simp]
lemma factorizationSheafSectionsEquiv_matrix (X : Cᵒᵖ)
    (y : (factorizationSheaf (DCAG.commRingSheafToRingSheaf O) F n l).obj.obj X) (k : Fin l)
    (i : Fin n) :
    (factorizationSheafSectionsEquiv O F n l X y).matrix k i =
      (sectionsFunctor J X).map
        (factorizationMatrix (DCAG.commRingSheafToRingSheaf O) F n l k i)
        ((factorizationIota (DCAG.commRingSheafToRingSheaf O) F n l).hom.app X y) :=
  rfl

/-! ### Compatibility with reading a factorization as the relation it factors -/

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- Two composites that agree have the same value on a section. -/
private lemma map_app_app_eq_of_comp_eq {P Q Q' A B : Sheaf J (Type w)} {f : P ⟶ Q} {g : Q ⟶ A}
    {h : A ⟶ B} {f' : P ⟶ Q'} {g' : Q' ⟶ B} (e : f ≫ g ≫ h = f' ≫ g') (X : Cᵒᵖ)
    (y : P.obj.obj X) :
    (sectionsFunctor J X).map h (g.hom.app X (f.hom.app X y)) =
      (sectionsFunctor J X).map g' (f'.hom.app X y) :=
  congrArg (fun m : P ⟶ B => (sectionsFunctor J X).map m y) e

/-- The relation a factorization factors is the same read either way. -/
theorem relationSheafSectionsEquiv_factorizationToRelation (X : Cᵒᵖ)
    (hc : ∀ (Y : Cᵒᵖ) (x y : (CategoryTheory.Sheaf.sectionsFunctor J Y).obj
      (CategoryTheory.Sheaf.ringSheaf (DCAG.commRingSheafToRingSheaf O))), x * y = y * x)
    (y : (DCAG.Sheaves.RelationSheaf.factorizationSheaf
      (DCAG.commRingSheafToRingSheaf O) F n l).obj.obj X) :
    relationSheafSectionsEquiv O F n X
        ((DCAG.Sheaves.RelationSheaf.factorizationToRelation
          (DCAG.commRingSheafToRingSheaf O) F n l hc).hom.app X y) =
      DCAG.SheafOfModules.relationOfFactorizationApp O F
        ⟨l, factorizationSheafSectionsEquiv O F n l X y⟩ := by
  let R := DCAG.commRingSheafToRingSheaf O
  have hcoeff (i : Fin n) : factorizationToRelation R F n l hc ≫ relationIota R F n ≫
      relationCoeff R F n i = factorizationIota R F n l ≫ factorizationCoeff R F n l i := by
    rw [← Category.assoc, factorizationToRelation_comp_relationIota, Category.assoc,
      factorizationToRelationAmbient_comp_relationCoeff]
  have helt (i : Fin n) : factorizationToRelation R F n l hc ≫ relationIota R F n ≫
      relationElt R F n i = factorizationIota R F n l ≫ factorizationElt R F n l i := by
    rw [← Category.assoc, factorizationToRelation_comp_relationIota, Category.assoc,
      factorizationToRelationAmbient_comp_relationElt]
  exact DCAG.SheafOfModules.RelationData.ext
    (funext fun i => map_app_app_eq_of_comp_eq (hcoeff i) X y)
    (funext fun i => (map_app_app_eq_of_comp_eq (helt i) X y).trans
      (sections_factorizationElt R F n l X i _))

/-- Every rank-`l` factorization datum is the datum of a section of the sheaf of rank-`l`
factorizations, compatibly with reading a factorization as the relation it factors. -/
theorem exists_sections_of_factorizationData (X : Cᵒᵖ)
    (hc : ∀ (Y : Cᵒᵖ) (x y : (CategoryTheory.Sheaf.sectionsFunctor J Y).obj
      (CategoryTheory.Sheaf.ringSheaf (DCAG.commRingSheafToRingSheaf O))), x * y = y * x)
    (d : DCAG.SheafOfModules.FactorizationData O F X n l) :
    ∃ y : (DCAG.Sheaves.RelationSheaf.factorizationSheaf
        (DCAG.commRingSheafToRingSheaf O) F n l).obj.obj X,
      relationSheafSectionsEquiv O F n X
          ((DCAG.Sheaves.RelationSheaf.factorizationToRelation
            (DCAG.commRingSheafToRingSheaf O) F n l hc).hom.app X y) =
        DCAG.SheafOfModules.relationOfFactorizationApp O F ⟨l, d⟩ :=
  ⟨(factorizationSheafSectionsEquiv O F n l X).symm d,
    (relationSheafSectionsEquiv_factorizationToRelation O F n l X hc _).trans
      (congrArg (fun e => DCAG.SheafOfModules.relationOfFactorizationApp O F ⟨l, e⟩)
        ((factorizationSheafSectionsEquiv O F n l X).apply_symm_apply d))⟩

end Comparison

end DCAG.Sheaves.RelationSheaf

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackFactorizationSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackRelationSheaf

/-!
# The sheaf of factorizations and its inverse image

Let `M` be a sheaf of `R`-modules on a site. A factorization of `n` sections through a free module
of rank `l` over `U` consists of coefficients `aᵢ`, generators `tₖ` and a matrix `B` with `∑ᵢ Bₖᵢ aᵢ
= 0` for every `k`. The sections are `∑ₖ Bₖᵢ • tₖ`.

## Main definitions

* `DCAG.Sheaves.RelationSheaf.factorizationSheaf`: the sheaf of factorizations.
* `DCAG.Sheaves.ToposPullback.factorizationSheafComparison`: the morphism from its inverse image to
  the sheaf of factorizations of the inverse image of `M`.

## References

* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Sheaf

universe w v u

namespace DCAG.Sheaves.RelationSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{w} R) (n l : ℕ)

/-- `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)`: `n` coefficients, `l` generators, and an `l × n` matrix. -/
abbrev factorizationAmbient : Sheaf J (Type w) :=
  (∏ᶜ fun _ : Fin n => ringSheaf R) ⨯
    ((∏ᶜ fun _ : Fin l => moduleSheaf R M) ⨯
      (∏ᶜ fun _ : Fin l => ∏ᶜ fun _ : Fin n => ringSheaf R))

/-- The `i`-th coefficient of a section of `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)`. -/
def factorizationCoeff (i : Fin n) : factorizationAmbient R M n l ⟶ ringSheaf R :=
  Limits.prod.fst ≫ Limits.Pi.π _ i

/-- The `k`-th generator of a section of `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)`. -/
def factorizationGen (k : Fin l) : factorizationAmbient R M n l ⟶ moduleSheaf R M :=
  Limits.prod.snd ≫ Limits.prod.fst ≫ Limits.Pi.π _ k

/-- The `(k, i)`-th matrix entry of a section of `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)`. -/
def factorizationMatrix (k : Fin l) (i : Fin n) : factorizationAmbient R M n l ⟶ ringSheaf R :=
  Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.Pi.π _ k ≫ Limits.Pi.π _ i

/-- The `k`-th row of the matrix condition, `∑ᵢ Bₖᵢ aᵢ`, as a generalized element of `R`. -/
def factorizationRow (k : Fin l) : factorizationAmbient R M n l ⟶ ringSheaf R :=
  ∑ i : Fin n, factorizationMatrix R M n l k i * factorizationCoeff R M n l i

/-- The matrix condition `B ∘ a = 0`, as a morphism into `Rˡ`. -/
def factorizationContract : factorizationAmbient R M n l ⟶ ∏ᶜ fun _ : Fin l => ringSheaf R :=
  Limits.Pi.lift (factorizationRow R M n l)

/-- The constantly-zero morphism into `Rˡ`.  `Sheaf J (Type w)` has no zero morphisms, so the
target of the equalizer below is written as an explicit `Pi.lift` of zeros. -/
def factorizationZero : factorizationAmbient R M n l ⟶ ∏ᶜ fun _ : Fin l => ringSheaf R :=
  Limits.Pi.lift (fun _ : Fin l => (0 : factorizationAmbient R M n l ⟶ ringSheaf R))

/-- `∑ₖ Bₖᵢ • tₖ`: the `i`-th element of the relation a factorization factors. -/
def factorizationElt (i : Fin n) : factorizationAmbient R M n l ⟶ moduleSheaf R M :=
  ∑ k : Fin l, factorizationMatrix R M n l k i • factorizationGen R M n l k

/-- The sheaf of rank-`l` finite-free factorizations of `n` sections annihilating a coefficient
vector. -/
def factorizationSheaf : Sheaf J (Type w) :=
  Limits.equalizer (factorizationContract R M n l) (factorizationZero R M n l)

/-- The inclusion of the sheaf of rank-`l` factorizations into `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)`. -/
def factorizationIota : factorizationSheaf R M n l ⟶ factorizationAmbient R M n l :=
  Limits.equalizer.ι _ _

/-- The defining equation of the sheaf of factorizations: the matrix condition holds on it. -/
lemma factorizationIota_comp_factorizationContract :
    factorizationIota R M n l ≫ factorizationContract R M n l =
      factorizationIota R M n l ≫ factorizationZero R M n l :=
  Limits.equalizer.condition _ _

/-- The useful form of the defining equation: on the sheaf of factorizations each of the `l`
rows `∑ᵢ Bₖᵢ aᵢ` vanishes. -/
lemma factorizationIota_comp_factorizationRow (k : Fin l) :
    factorizationIota R M n l ≫ factorizationRow R M n l k = 0 := by
  have h : (factorizationIota R M n l ≫ factorizationContract R M n l) ≫
        Limits.Pi.π (fun _ : Fin l => ringSheaf R) k =
      (factorizationIota R M n l ≫ factorizationZero R M n l) ≫
        Limits.Pi.π (fun _ : Fin l => ringSheaf R) k :=
    congrArg (fun m => m ≫ Limits.Pi.π (fun _ : Fin l => ringSheaf R) k)
      (factorizationIota_comp_factorizationContract R M n l)
  rw [Category.assoc, Category.assoc, factorizationContract, factorizationZero,
    Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π] at h
  rw [h, comp_hom_ringZero]

/-- On sections, the `k`-th row is the expected sum: its value at a section of
`Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)` over `X` is `∑ᵢ Bₖᵢ aᵢ`. -/
lemma sections_factorizationRow (X : Cᵒᵖ) (k : Fin l)
    (p : (sectionsFunctor J X).obj (factorizationAmbient R M n l)) :
    (sectionsFunctor J X).map (factorizationRow R M n l k) p =
      ∑ i : Fin n, (sectionsFunctor J X).map (factorizationMatrix R M n l k i) p *
        (sectionsFunctor J X).map (factorizationCoeff R M n l i) p := by
  rw [factorizationRow, sectionsFunctor_map_hom_ringSum]
  exact Finset.sum_congr rfl fun i _ => sectionsFunctor_map_hom_mul X _ _ p

/-- On sections, the `i`-th exhibited element is the expected sum: its value at a section of
`Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)` over `X` is `∑ₖ Bₖᵢ • tₖ`. -/
lemma sections_factorizationElt (X : Cᵒᵖ) (i : Fin n)
    (p : (sectionsFunctor J X).obj (factorizationAmbient R M n l)) :
    (sectionsFunctor J X).map (factorizationElt R M n l i) p =
      ∑ k : Fin l, (sectionsFunctor J X).map (factorizationMatrix R M n l k i) p •
        (sectionsFunctor J X).map (factorizationGen R M n l k) p := by
  rw [factorizationElt, sectionsFunctor_map_hom_sum]
  exact Finset.sum_congr rfl fun k _ => sectionsFunctor_map_hom_smul X _ _ p

end DCAG.Sheaves.RelationSheaf

/-! ## The inverse image of the sheaf of factorizations -/

namespace DCAG.Sheaves.ToposPullback

open DCAG.Sheaves.RelationSheaf

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (R : Sheaf K RingCat.{ww'}) (M : SheafOfModules.{ww'} R) (n l : ℕ)

/-- The comparison identifying the inverse image of `Mˡ ⨯ (Rⁿ)ˡ` with the corresponding product for
the inverse-image sheaf of rings and module. -/
def factorizationTailComparison :
    Φ.obj ((∏ᶜ fun _ : Fin l => moduleSheaf R M) ⨯
        (∏ᶜ fun _ : Fin l => ∏ᶜ fun _ : Fin n => ringSheaf R)) ≅
      (∏ᶜ fun _ : Fin l => Φ.obj (moduleSheaf R M)) ⨯
        (∏ᶜ fun _ : Fin l => ∏ᶜ fun _ : Fin n => Φ.obj (ringSheaf R)) :=
  Limits.PreservesLimitPair.iso Φ _ _ ≪≫
    Limits.prod.mapIso (Limits.PreservesProduct.iso Φ (fun _ : Fin l => moduleSheaf R M))
      (Limits.PreservesProduct.iso Φ (fun _ : Fin l => ∏ᶜ fun _ : Fin n => ringSheaf R) ≪≫
        Limits.Pi.mapIso fun _ : Fin l =>
          Limits.PreservesProduct.iso Φ (fun _ : Fin n => ringSheaf R))

/-- The comparison identifying the inverse image of the factorization ambient with the corresponding
product for the inverse-image sheaf of rings and module. -/
def factorizationAmbientComparison :
    Φ.obj (factorizationAmbient R M n l) ≅
      (∏ᶜ fun _ : Fin n => Φ.obj (ringSheaf R)) ⨯
        ((∏ᶜ fun _ : Fin l => Φ.obj (moduleSheaf R M)) ⨯
          (∏ᶜ fun _ : Fin l => ∏ᶜ fun _ : Fin n => Φ.obj (ringSheaf R))) :=
  Limits.PreservesLimitPair.iso Φ _ _ ≪≫
    Limits.prod.mapIso (Limits.PreservesProduct.iso Φ (fun _ : Fin n => ringSheaf R))
      (factorizationTailComparison J Φ R M n l)

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})] in
/-- The tail comparison undoes the inverse image of the `k`-th generator projection. -/
lemma factorizationTailComparison_inv_comp_map_gen (k : Fin l) :
    (factorizationTailComparison J Φ R M n l).inv ≫
        Φ.map (Limits.prod.fst ≫ Limits.Pi.π (fun _ : Fin l => moduleSheaf R M) k) =
      Limits.prod.fst ≫ Limits.Pi.π (fun _ : Fin l => Φ.obj (moduleSheaf R M)) k := by
  rw [Φ.map_comp, factorizationTailComparison, Iso.trans_inv, Category.assoc,
    ← Category.assoc (Limits.PreservesLimitPair.iso Φ _ _).inv,
    Limits.PreservesLimitPair.iso_inv_fst, Limits.prod.mapIso_inv,
    ← Category.assoc (Limits.prod.map _ _), Limits.prod.map_fst, Category.assoc,
    preservesProductIso_inv_comp_map_π]

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})] in
/-- The tail comparison undoes the inverse image of the `(k, i)`-th matrix projection. -/
lemma factorizationTailComparison_inv_comp_map_matrix (k : Fin l) (i : Fin n) :
    (factorizationTailComparison J Φ R M n l).inv ≫
        Φ.map (Limits.prod.snd ≫
          Limits.Pi.π (fun _ : Fin l => ∏ᶜ fun _ : Fin n => ringSheaf R) k ≫
            Limits.Pi.π (fun _ : Fin n => ringSheaf R) i) =
      Limits.prod.snd ≫
        Limits.Pi.π (fun _ : Fin l => ∏ᶜ fun _ : Fin n => Φ.obj (ringSheaf R)) k ≫
          Limits.Pi.π (fun _ : Fin n => Φ.obj (ringSheaf R)) i := by
  rw [Φ.map_comp, factorizationTailComparison, Iso.trans_inv, Category.assoc,
    ← Category.assoc (Limits.PreservesLimitPair.iso Φ _ _).inv,
    Limits.PreservesLimitPair.iso_inv_snd, Limits.prod.mapIso_inv,
    ← Category.assoc (Limits.prod.map _ _), Limits.prod.map_snd, Category.assoc,
    Iso.trans_inv, Φ.map_comp, Category.assoc,
    ← Category.assoc (Limits.PreservesProduct.iso Φ _).inv,
    preservesProductIso_inv_comp_map_π, ← Category.assoc (Limits.Pi.mapIso _).inv,
    Limits.Pi.mapIso_inv_π, Category.assoc, preservesProductIso_inv_comp_map_π]

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})] in
/-- The comparison undoes the inverse image of the `i`-th coefficient projection. -/
lemma factorizationAmbientComparison_inv_comp_map_factorizationCoeff (i : Fin n) :
    (factorizationAmbientComparison J Φ R M n l).inv ≫ Φ.map (factorizationCoeff R M n l i) =
      Limits.prod.fst ≫ Limits.Pi.π (fun _ : Fin n => Φ.obj (ringSheaf R)) i := by
  rw [factorizationCoeff, Φ.map_comp, factorizationAmbientComparison, Iso.trans_inv,
    Category.assoc, ← Category.assoc (Limits.PreservesLimitPair.iso Φ _ _).inv,
    Limits.PreservesLimitPair.iso_inv_fst, Limits.prod.mapIso_inv,
    ← Category.assoc (Limits.prod.map _ _), Limits.prod.map_fst, Category.assoc,
    preservesProductIso_inv_comp_map_π]

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})] in
/-- The comparison undoes the inverse image of the `k`-th generator projection. -/
lemma factorizationAmbientComparison_inv_comp_map_factorizationGen (k : Fin l) :
    (factorizationAmbientComparison J Φ R M n l).inv ≫ Φ.map (factorizationGen R M n l k) =
      Limits.prod.snd ≫ Limits.prod.fst ≫
        Limits.Pi.π (fun _ : Fin l => Φ.obj (moduleSheaf R M)) k := by
  rw [factorizationGen, Φ.map_comp, factorizationAmbientComparison, Iso.trans_inv,
    Category.assoc, ← Category.assoc (Limits.PreservesLimitPair.iso Φ _ _).inv,
    Limits.PreservesLimitPair.iso_inv_snd, Limits.prod.mapIso_inv,
    ← Category.assoc (Limits.prod.map _ _), Limits.prod.map_snd, Category.assoc,
    factorizationTailComparison_inv_comp_map_gen]

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})] in
/-- The comparison undoes the inverse image of the `(k, i)`-th matrix projection. -/
lemma factorizationAmbientComparison_inv_comp_map_factorizationMatrix (k : Fin l) (i : Fin n) :
    (factorizationAmbientComparison J Φ R M n l).inv ≫
        Φ.map (factorizationMatrix R M n l k i) =
      Limits.prod.snd ≫ Limits.prod.snd ≫
        Limits.Pi.π (fun _ : Fin l => ∏ᶜ fun _ : Fin n => Φ.obj (ringSheaf R)) k ≫
          Limits.Pi.π (fun _ : Fin n => Φ.obj (ringSheaf R)) i := by
  rw [factorizationMatrix, Φ.map_comp, factorizationAmbientComparison, Iso.trans_inv,
    Category.assoc, ← Category.assoc (Limits.PreservesLimitPair.iso Φ _ _).inv,
    Limits.PreservesLimitPair.iso_inv_snd, Limits.prod.mapIso_inv,
    ← Category.assoc (Limits.prod.map _ _), Limits.prod.map_snd, Category.assoc,
    factorizationTailComparison_inv_comp_map_matrix]

/-- The inverse image of the `i`-th coefficient projection, read as a generalized element of the
inverse-image sheaf of rings, is the `i`-th coefficient projection. -/
lemma inverseImageRingElt_factorizationCoeff (i : Fin n) :
    inverseImageRingElt J Φ (factorizationAmbientComparison J Φ R M n l).inv
        (factorizationCoeff R M n l i) =
      factorizationCoeff (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l i :=
  factorizationAmbientComparison_inv_comp_map_factorizationCoeff J Φ R M n l i

/-- The inverse image of the `k`-th generator projection, read as a generalized element of the
inverse-image module, is the `k`-th generator projection. -/
lemma inverseImageModuleElt_factorizationGen (k : Fin l) :
    inverseImageModuleElt J Φ (factorizationAmbientComparison J Φ R M n l).inv
        (factorizationGen R M n l k) =
      factorizationGen (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l k :=
  factorizationAmbientComparison_inv_comp_map_factorizationGen J Φ R M n l k

/-- The inverse image of the `(k, i)`-th matrix projection, read as a generalized element of the
inverse-image sheaf of rings, is the `(k, i)`-th matrix projection. -/
lemma inverseImageRingElt_factorizationMatrix (k : Fin l) (i : Fin n) :
    inverseImageRingElt J Φ (factorizationAmbientComparison J Φ R M n l).inv
        (factorizationMatrix R M n l k i) =
      factorizationMatrix (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l k i :=
  factorizationAmbientComparison_inv_comp_map_factorizationMatrix J Φ R M n l k i

/-- The inverse image of a row is the row of the inverse images. -/
theorem inverseImageRingElt_factorizationRow (k : Fin l) :
    inverseImageRingElt J Φ (factorizationAmbientComparison J Φ R M n l).inv
        (factorizationRow R M n l k) =
      factorizationRow (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l k := by
  refine (inverseImageRingElt_sum J Φ Finset.univ
    (factorizationAmbientComparison J Φ R M n l).inv
    (fun i : Fin n =>
      factorizationMatrix R M n l k i * factorizationCoeff R M n l i)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inverseImageRingElt_mul, inverseImageRingElt_factorizationMatrix]
  exact congrArg _ (inverseImageRingElt_factorizationCoeff ..)

/-- The inverse image of an exhibited element is the exhibited element of the inverse images. -/
theorem inverseImageModuleElt_factorizationElt (i : Fin n) :
    inverseImageModuleElt J Φ (factorizationAmbientComparison J Φ R M n l).inv
        (factorizationElt R M n l i) =
      factorizationElt (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l i := by
  refine (inverseImageModuleElt_sum J Φ Finset.univ
    (factorizationAmbientComparison J Φ R M n l).inv
    (fun k : Fin l =>
      factorizationMatrix R M n l k i • factorizationGen R M n l k)).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inverseImageModuleElt_smul, inverseImageRingElt_factorizationMatrix]
  exact congrArg _ (inverseImageModuleElt_factorizationGen ..)

/-- The `hom` form of `DCAG.Sheaves.ToposPullback.inverseImageRingElt_factorizationRow`: the
comparison carries the inverse image of the `k`-th row to the `k`-th row of the inverse
images. -/
lemma factorizationAmbientComparison_hom_comp_factorizationRow (k : Fin l) :
    (factorizationAmbientComparison J Φ R M n l).hom ≫
        factorizationRow (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l k =
      Φ.map (factorizationRow R M n l k) :=
  ((Iso.inv_comp_eq _).mp (inverseImageRingElt_factorizationRow J Φ R M n l k)).symm

/-- The `hom` form of the statement that the inverse image of the zero generalized element of a
sheaf of rings is zero, at the shape the matrix condition uses. -/
lemma factorizationAmbientComparison_hom_comp_ringZero :
    (factorizationAmbientComparison J Φ R M n l).hom ≫
        (0 : factorizationAmbient (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l ⟶
          ringSheaf (pullbackRingSheaf J Φ R)) =
      Φ.map (0 : factorizationAmbient R M n l ⟶ ringSheaf R) :=
  ((Iso.inv_comp_eq _).mp
    (inverseImageRingElt_zero J Φ (factorizationAmbientComparison J Φ R M n l).inv)).symm

/-- A morphism that is compatible with each factor of a lift into a product carries the inverse
image of the lift to the lift, read through the product comparison. -/
private theorem comp_piLift_eq_map_piLift_comp_iso {E F : Type*} [Category E] [Category F]
    (G : E ⥤ F) {ι : Type} {A : ι → E} [HasProduct A] [HasProduct fun i => G.obj (A i)]
    [PreservesLimit (Discrete.functor A) G] {Z : E} {W : F} (e : G.obj Z ⟶ W)
    (f : ∀ i, W ⟶ G.obj (A i)) (g : ∀ i, Z ⟶ A i) (h : ∀ i, e ≫ f i = G.map (g i)) :
    e ≫ Limits.Pi.lift f = G.map (Limits.Pi.lift g) ≫ (Limits.PreservesProduct.iso G A).hom :=
  Limits.Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Limits.Pi.lift_comp_π, h, Category.assoc, Limits.PreservesProduct.iso_hom,
      Limits.piComparison_comp_π, ← G.map_comp, Limits.Pi.lift_comp_π]

/-- The contraction for the inverse images is the inverse image of the contraction, under the
comparison of products. -/
theorem factorizationAmbientComparison_hom_comp_factorizationContract :
    (factorizationAmbientComparison J Φ R M n l).hom ≫
        factorizationContract (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l =
      Φ.map (factorizationContract R M n l) ≫
        (Limits.PreservesProduct.iso Φ (fun _ : Fin l => ringSheaf R)).hom := by
  exact comp_piLift_eq_map_piLift_comp_iso Φ _ _ _
    (factorizationAmbientComparison_hom_comp_factorizationRow J Φ R M n l)

/-- The counterpart of
`DCAG.Sheaves.ToposPullback.factorizationAmbientComparison_hom_comp_factorizationContract` for
the zero morphism into `Rˡ`. -/
theorem factorizationAmbientComparison_hom_comp_factorizationZero :
    (factorizationAmbientComparison J Φ R M n l).hom ≫
        factorizationZero (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l =
      Φ.map (factorizationZero R M n l) ≫
        (Limits.PreservesProduct.iso Φ (fun _ : Fin l => ringSheaf R)).hom :=
  comp_piLift_eq_map_piLift_comp_iso Φ _ _ _
    fun _ => factorizationAmbientComparison_hom_comp_ringZero J Φ R M n l

omit [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})] in
/-- The inverse image of the defining equation of the sheaf of factorizations, read through the
product comparison. -/
lemma map_factorizationIota_comp_map_factorizationContract_comp_piComparison :
    Φ.map (factorizationIota R M n l) ≫ Φ.map (factorizationContract R M n l) ≫
        (Limits.PreservesProduct.iso Φ (fun _ : Fin l => ringSheaf R)).hom =
      Φ.map (factorizationIota R M n l) ≫ Φ.map (factorizationZero R M n l) ≫
        (Limits.PreservesProduct.iso Φ (fun _ : Fin l => ringSheaf R)).hom := by
  rw [← Category.assoc, ← Category.assoc, ← Φ.map_comp, ← Φ.map_comp,
    factorizationIota_comp_factorizationContract]

/-- The generalized element of `Rⁿ ⨯ (Mˡ ⨯ (Rⁿ)ˡ)` underlying the inverse image of a factorization
satisfies the matrix condition of the inverse images. -/
lemma map_factorizationIota_comp_hom_comp_factorizationContract :
    (Φ.map (factorizationIota R M n l) ≫ (factorizationAmbientComparison J Φ R M n l).hom) ≫
        factorizationContract (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l =
      (Φ.map (factorizationIota R M n l) ≫ (factorizationAmbientComparison J Φ R M n l).hom) ≫
        factorizationZero (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (fun m => Φ.map (factorizationIota R M n l) ≫ m)
    (factorizationAmbientComparison_hom_comp_factorizationContract J Φ R M n l)).trans ?_
  refine Eq.trans ?_ (congrArg (fun m => Φ.map (factorizationIota R M n l) ≫ m)
    (factorizationAmbientComparison_hom_comp_factorizationZero J Φ R M n l).symm)
  exact map_factorizationIota_comp_map_factorizationContract_comp_piComparison J Φ R M n l

/-- The morphism from the inverse image of the sheaf of factorizations to the sheaf of
factorizations of the inverse image. -/
def factorizationSheafComparison :
    Φ.obj (factorizationSheaf R M n l) ⟶
      factorizationSheaf (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l :=
  Limits.equalizer.lift
    (Φ.map (factorizationIota R M n l) ≫ (factorizationAmbientComparison J Φ R M n l).hom)
    (map_factorizationIota_comp_hom_comp_factorizationContract J Φ R M n l)

/-- The comparison morphism is compatible with the two inclusions into the ambient product: the
inverse image of a factorization has the expected coefficients, generators and matrix. -/
lemma factorizationSheafComparison_comp_factorizationIota :
    factorizationSheafComparison J Φ R M n l ≫
        factorizationIota (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l =
      Φ.map (factorizationIota R M n l) ≫ (factorizationAmbientComparison J Φ R M n l).hom :=
  Limits.equalizer.lift_ι _ _

end DCAG.Sheaves.ToposPullback

end

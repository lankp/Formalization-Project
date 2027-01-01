/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/FilteredColimitShifts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.Logic.Equiv.PartialEquiv
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.Tags.StacksAttribute

/-!
# Split filtered resolutions and generation of the derived category by shifts of the ring

Let `R` be a ring. Every cochain complex of `R`-modules receives a quasi-isomorphism from a complex
carrying an exhaustive filtration whose successive inclusions split degreewise and whose graded
pieces are coproducts of shifts of the regular module. The filtration produces the canonical
mapping-telescope distinguished triangle in the derived category.

## Main definitions

* `CochainComplex.KFlat.SplitFilteredFreeResolution`: such a resolution together with its canonical
  mapping-telescope triangle.

## Main results

* `CochainComplex.KFlat.property_of_coproducts_of_two_out_of_three_of_shifts`: every complex of
  `R`-modules admits a `SplitFilteredFreeResolution`, and every property of objects of `D(R)`
  closed under coproducts, satisfying two-out-of-three for distinguished triangles and holding
  on all shifts of `R`, holds on all of `D(R)`.


## References

* [The Stacks Project, Tag 09PB](https://stacks.math.columbia.edu/tag/09PB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ZeroObject

attribute [local instance] HasDerivedCategory.standard

open DCAG.HomologyColimit

namespace CochainComplex.KFlat

universe u v w

/-- A quasi-isomorphism `P ⟶ M` from a complex with an exhaustive filtration, whose inclusions split
in each degree and whose graded pieces are coproducts of shifts of `R`, with the canonical
mapping-telescope triangle of the filtration ([Stacks, Tag 09PB]). The maps `toP p` exhibit the
stages as subcomplexes of `P`, and `alpha_ι` and `beta_ι` characterize the two telescope maps on
every summand. -/
structure SplitFilteredFreeResolution {R : Type u} [Ring R] [Small.{v} R]
    (M : CochainComplex (ModuleCat.{v} R) ℤ) where
  /-- The complex resolving `M`. -/
  P : CochainComplex (ModuleCat.{v} R) ℤ
  /-- The quasi-isomorphism from the resolution. -/
  f : P ⟶ M
  /-- The map `f` is a quasi-isomorphism. -/
  quasiIso : QuasiIso f
  /-- The nonnegative stages of the filtration. -/
  F : ℕ → CochainComplex (ModuleCat.{v} R) ℤ
  /-- The inclusion of one filtration stage in the next. -/
  inclusion : ∀ p, F p ⟶ F (p + 1)
  /-- The inclusion of each filtration stage in `P`. -/
  toP : ∀ p, F p ⟶ P
  inclusion_toP : ∀ p, inclusion p ≫ toP (p + 1) = toP p
  /-- Each inclusion `F p ⟶ P` is injective in every degree. -/
  toP_injective : ∀ p n, Function.Injective ((toP p).f n)
  /-- Each successive inclusion is split in every degree. -/
  inclusion_split : ∀ p n, IsSplitMono ((inclusion p).f n)
  /-- The filtration is exhaustive in every degree. -/
  exhaustive : ∀ n (x : P.X n), ∃ p, ∃ y : (F p).X n, (toP p).f n y = x
  /-- The quotient complex `F (p + 1) / F p`. -/
  quotient : ℕ → CochainComplex (ModuleCat.{v} R) ℤ
  /-- The projection `F (p + 1) ⟶ F (p + 1) / F p`. -/
  quotientMap : ∀ p, F (p + 1) ⟶ quotient p
  inclusion_quotientMap : ∀ p, inclusion p ≫ quotientMap p = 0
  /-- The sequence `F p ⟶ F (p + 1) ⟶ F (p + 1) / F p` is short exact. -/
  quotient_shortExact : ∀ p,
    (ShortComplex.mk (inclusion p) (quotientMap p) (inclusion_quotientMap p)).ShortExact
  /-- The shifts occurring in `F 0 = F 0 / F (-1)`. -/
  bottomShiftIndex : Type v
  /-- The shift of the summand of `F 0` indexed by each element of `bottomShiftIndex`. -/
  bottomShiftAmount : bottomShiftIndex → ℤ
  /-- The stage `F 0` is the coproduct of the shifts by `bottomShiftAmount j` of the complex `R` in
  degree `0`. -/
  bottomIso : F 0 ≅ ∐ (fun j : bottomShiftIndex ↦
    ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj
      (ModuleCat.of R (Shrink.{v} R)))
      ⟦bottomShiftAmount j⟧)
  /-- The shifts occurring in each successive quotient. -/
  shiftIndex : ℕ → Type v
  /-- The shift of the summand of the `p`-th quotient indexed by each element of `shiftIndex p`. -/
  shiftAmount : ∀ p, shiftIndex p → ℤ
  /-- The quotient `F (p + 1) / F p` is the coproduct of the shifts by `shiftAmount p j` of the
  complex `R` in degree `0`. -/
  quotientIso : ∀ p, quotient p ≅ ∐ (fun j : shiftIndex p ↦
    ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj
      (ModuleCat.of R (Shrink.{v} R)))
      ⟦shiftAmount p j⟧)
  /-- A chosen model for the coproduct of all filtration stages. -/
  telescope : CochainComplex (ModuleCat.{v} R) ℤ
  /-- The identification of `telescope` with the coproduct of the stages `F p`. -/
  telescopeIso : telescope ≅ ∐ F
  /-- The map `1 - shift` on the telescope. -/
  alpha : telescope ⟶ telescope
  /-- The map from the telescope induced by all inclusions `F p ⟶ P`. -/
  beta : telescope ⟶ P
  alpha_ι : ∀ p, Sigma.ι F p ≫ telescopeIso.inv ≫ alpha =
    Sigma.ι F p ≫ telescopeIso.inv -
      inclusion p ≫ Sigma.ι F (p + 1) ≫ telescopeIso.inv
  beta_ι : ∀ p, Sigma.ι F p ≫ telescopeIso.inv ≫ beta = toP p
  /-- The connecting morphism of the telescope triangle after replacing `P` by `M`. -/
  delta : DerivedCategory.Q.obj M ⟶ (DerivedCategory.Q.obj telescope)⟦(1 : ℤ)⟧
  telescope_distinguished : Triangle.mk (DerivedCategory.Q.map alpha)
    (DerivedCategory.Q.map (beta ≫ f)) delta ∈ distinguishedTriangles

private theorem property_of_iso
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    (T : C → Prop)
    (htri : ∀ Δ : Triangle C, Δ ∈ distinguishedTriangles →
      (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧
      (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂))
    {X Y : C} (e : X ≅ Y) (hX : T X) : T Y := by
  have hzero : T (0 : C) :=
    (htri _ (contractible_distinguished X)).1 hX hX
  let Δ := Triangle.mk e.hom (0 : Y ⟶ 0) 0
  have hΔ : Δ ∈ distinguishedTriangles :=
    isomorphic_distinguished _ (contractible_distinguished X) _
      (Triangle.isoMk Δ (contractibleTriangle X) (Iso.refl _) e.symm (Iso.refl _)
        (e.hom_inv_id.trans (Category.comp_id _).symm)
        (Limits.zero_comp.trans Limits.comp_zero.symm)
        (Limits.zero_comp.trans Limits.comp_zero.symm))
  exact (htri Δ hΔ).2 hX hzero

private theorem property_coproduct_of_small
    {C : Type*} [Category* C] (T : C → Prop)
    (hiso : ∀ {X Y : C}, (X ≅ Y) → T X → T Y)
    (hsum : ∀ {I : Type v} (K : I → C) [HasCoproduct K],
      (∀ i, T (K i)) → T (∐ K))
    {I : Type w} [Small.{v} I] (K : I → C) [HasCoproduct K]
    (hK : ∀ i, T (K i)) : T (∐ K) := by
  let e := (equivShrink.{v} I).symm
  let L := K ∘ e
  have : HasCoproduct L := hasCoproduct_of_equiv_of_iso K L e (fun _ ↦ Iso.refl _)
  exact hiso (Sigma.reindex e K) (hsum L (fun i ↦ hK (e i)))

private theorem property_map_coproduct
    {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) (T : D → Prop)
    (hiso : ∀ {X Y : D}, (X ≅ Y) → T X → T Y)
    (hsum : ∀ {I : Type v} (K : I → D) [HasCoproduct K],
      (∀ i, T (K i)) → T (∐ K))
    {I : Type w} [Small.{v} I] (K : I → C) [HasCoproduct K]
    [PreservesColimit (Discrete.functor K) G]
    (hK : ∀ i, T (G.obj (K i))) : T (G.obj (∐ K)) := by
  have : HasCoproduct (fun i ↦ G.obj (K i)) :=
    ⟨_, isColimitOfHasCoproductOfPreservesColimit G K⟩
  exact hiso (PreservesCoproduct.iso G K).symm
    (property_coproduct_of_small T hiso hsum _ hK)

private theorem moduleCat_Q_preservesCoproducts
    {R : Type u} [Ring R] [Small.{v} R] (I : Type v) :
    PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := ModuleCat.{v} R)) := by
  have : HasExactColimitsOfShape (Discrete I) (ModuleCat.{v} R) :=
    HasExactColimitsOfShape.domain_of_functor (Discrete I)
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
  exact DerivedCategory.preservesColimitsOfShape_discrete_Q _ I

namespace Telescope

variable {C : Type*} [Category C] [Preadditive C]

/-- The map `1 - shift` of the coproduct of the terms of a sequence. -/
private noncomputable def alpha (D : ℕ ⥤ C) [HasCoproduct D.obj] : ∐ D.obj ⟶ ∐ D.obj :=
  Sigma.desc fun p ↦ Sigma.ι D.obj p - D.map (homOfLE (Nat.le_succ p)) ≫ Sigma.ι D.obj (p + 1)

/-- The map from the coproduct of the terms of a sequence to its colimit. -/
private noncomputable def beta (D : ℕ ⥤ C) [HasCoproduct D.obj] [HasColimit D] :
    ∐ D.obj ⟶ colimit D := Sigma.desc (colimit.ι D)

@[local simp] private lemma ι_alpha (D : ℕ ⥤ C) [HasCoproduct D.obj] (p : ℕ) :
    Sigma.ι D.obj p ≫ alpha D =
      Sigma.ι D.obj p - D.map (homOfLE (Nat.le_succ p)) ≫ Sigma.ι D.obj (p + 1) := by
  simp [alpha]

omit [Preadditive C] in
@[local simp] private lemma ι_beta (D : ℕ ⥤ C) [HasCoproduct D.obj] [HasColimit D] (p : ℕ) :
    Sigma.ι D.obj p ≫ beta D = colimit.ι D p := by simp [beta]

private lemma alpha_beta (D : ℕ ⥤ C) [HasCoproduct D.obj] [HasColimit D] :
    alpha D ≫ beta D = 0 := by
  ext p
  simp [alpha, beta, Preadditive.sub_comp]

/-- The cocone over the sequence `D` given by a map out of the coproduct that vanishes on `1 -
shift`. -/
private noncomputable def cocone (D : ℕ ⥤ C) [HasCoproduct D.obj]
    (s : CokernelCofork (alpha D)) : Cocone D where
  pt := s.pt
  ι := NatTrans.ofSequence (fun p ↦ Sigma.ι D.obj p ≫ s.π) (by
    intro p
    have h := congrArg (Sigma.ι D.obj p ≫ ·) s.condition
    simp only [← Category.assoc, ι_alpha, Preadditive.sub_comp, comp_zero] at h
    simpa [Category.assoc] using (sub_eq_zero.mp h).symm)

/-- The colimit of a sequence is the cokernel of `1 - shift`. -/
private noncomputable def isCokernel (D : ℕ ⥤ C) [HasCoproduct D.obj] [HasColimit D] :
    IsColimit (CokernelCofork.ofπ (beta D) (alpha_beta D)) := by
  apply Cofork.IsColimit.mk _ (fun s ↦ colimit.desc D (cocone D s))
  · intro s
    ext p
    simp [beta, cocone]
  · intro s m hm
    apply colimit.hom_ext (F := D)
    intro p
    have h := congrArg (Sigma.ι D.obj p ≫ ·) hm
    simpa [beta, cocone] using h

/-- The components of a retraction of the map `1 - shift`, when each transition map has the
retraction `r p`. -/
private noncomputable def retractions {F : ℕ → C} {X : C}
    (ι : ∀ p, F p ⟶ X) (r : ∀ p, F (p + 1) ⟶ F p) : ∀ p, F p ⟶ X
  | 0 => 0
  | p + 1 => r p ≫ (retractions ι r p - ι p)

private theorem isSplitMono_of_cofan {F : ℕ → C} {X : C}
    (ι : ∀ p, F p ⟶ X) (hc : IsColimit (Cofan.mk X ι))
    (inc : ∀ p, F p ⟶ F (p + 1)) (hsplit : ∀ p, IsSplitMono (inc p))
    (a : X ⟶ X) (ha : ∀ p, ι p ≫ a = ι p - inc p ≫ ι (p + 1)) :
    IsSplitMono a := by
  let r := retractions ι (fun p ↦ @retraction _ _ _ _ (inc p) (hsplit p))
  let ρ := hc.desc (Cofan.mk X r)
  have hρ (p : ℕ) : ι p ≫ ρ = r p := hc.fac _ ⟨p⟩
  refine ⟨⟨⟨ρ, ?_⟩⟩⟩
  apply hc.hom_ext
  rintro ⟨p⟩
  change ι p ≫ (a ≫ ρ) = ι p ≫ 𝟙 X
  rw [← Category.assoc, ha, Preadditive.sub_comp, Category.assoc, hρ, hρ]
  have hrec : inc p ≫ r (p + 1) = r p - ι p := by
    have := hsplit p
    simp [r, retractions, ← Category.assoc]
  rw [hrec, Category.comp_id]
  abel

end Telescope

namespace Resolution

open CochainComplex CochainComplex.HomComplex HomologicalComplex

variable {R : Type u} [Ring R] [Small.{v} R]

/-- The ring `R` as a module over itself, in the universe `v`. -/
private noncomputable abbrev regular := ModuleCat.of R (Shrink.{v} R)

/-- The linear map from `R` that takes `1` to `x`. -/
private noncomputable def regularMap {X : ModuleCat.{v} R} (x : X) : regular (R := R) ⟶ X :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton R X x).comp (Shrink.linearEquiv R R).toLinearMap)

/-- The element `1` of the module `R`. -/
private noncomputable def regularOne : regular (R := R) := (Shrink.linearEquiv R R).symm 1

@[local simp] private lemma regularMap_one {X : ModuleCat.{v} R} (x : X) :
    regularMap x (regularOne (R := R)) = x := by
  simp [regularMap, regularOne]

@[local simp] private lemma regularMap_comp {X Y : ModuleCat.{v} R} (x : X) (f : X ⟶ Y) :
    regularMap x ≫ f = regularMap (f x) := by
  ext r
  simp [regularMap]

@[local simp] private lemma regularMap_zero (X : ModuleCat.{v} R) :
    regularMap (0 : X) = 0 := by
  ext r
  simp [regularMap]

/-- The module `R` in degree `n`, as a complex. -/
private noncomputable abbrev cell (n : ℤ) :=
  (singleFunctor (ModuleCat.{v} R) n).obj (regular (R := R))

/-- The generator `1` of the cell in degree `n`. -/
private noncomputable def cellGenerator (n : ℤ) : (cell (R := R) n).X n :=
  (singleObjXSelf (.up ℤ) n (regular (R := R))).inv (regularOne (R := R))

/-- The map from the cell of degree `n` that takes the generator to the cocycle `x`. -/
private noncomputable def fromCell {X : CochainComplex (ModuleCat.{v} R) ℤ}
    (n : ℤ) (x : X.X n) (hx : X.d n (n + 1) x = 0) : cell n ⟶ X :=
  (Cocycle.fromSingleMk (regularMap x) (add_zero n) (n + 1) rfl (by simp [hx])).homOf

@[local simp] private lemma fromCell_cochain {X : CochainComplex (ModuleCat.{v} R) ℤ}
    (n : ℤ) (x : X.X n) (hx : X.d n (n + 1) x = 0) :
    Cochain.ofHom (fromCell n x hx) = Cochain.fromSingleMk (regularMap x) (add_zero n) := by
  simp [fromCell]

@[local simp] private lemma fromCell_generator {X : CochainComplex (ModuleCat.{v} R) ℤ}
    (n : ℤ) (x : X.X n) (hx : X.d n (n + 1) x = 0) :
    (fromCell n x hx).f n (cellGenerator n) = x := by
  have h := Cochain.congr_v (fromCell_cochain n x hx) n n (add_zero n)
  simp only [Cochain.ofHom_v, Cochain.fromSingleMk_v] at h
  rw [h]
  change ((singleObjXSelf (.up ℤ) n (regular (R := R))).inv ≫
    (singleObjXSelf (.up ℤ) n (regular (R := R))).hom ≫ regularMap x) regularOne = x
  rw [Iso.inv_hom_id_assoc]
  exact regularMap_one x

/-- The cochain on a coproduct of complexes with given restrictions to the summands. -/
private noncomputable def cochainDesc {I : Type v}
    (K : I → CochainComplex (ModuleCat.{v} R) ℤ)
    {Y : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}
    (H : ∀ i, Cochain (K i) Y n) : Cochain (∐ K) Y n :=
  Cochain.mk fun p q hpq ↦
    Cofan.IsColimit.desc (isColimitCoproductEval K p) fun i ↦ (H i).v p q hpq

omit [Small.{v} R] in
@[local simp] private lemma cochainDesc_ι {I : Type v}
    (K : I → CochainComplex (ModuleCat.{v} R) ℤ)
    {Y : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}
    (H : ∀ i, Cochain (K i) Y n) (i : I) :
    (Cochain.ofHom (Sigma.ι K i)).comp (cochainDesc K H) (zero_add n) = H i := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_v _ _ _ p p q (add_zero p) hpq, Cochain.ofHom_v]
  exact Cofan.IsColimit.fac (isColimitCoproductEval K p) _ i

omit [Small.{v} R] in
private lemma cochain_ext {I : Type v}
    (K : I → CochainComplex (ModuleCat.{v} R) ℤ)
    {Y : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}
    {a b : Cochain (∐ K) Y n}
    (h : ∀ i, (Cochain.ofHom (Sigma.ι K i)).comp a (zero_add n) =
      (Cochain.ofHom (Sigma.ι K i)).comp b (zero_add n)) : a = b := by
  apply Cochain.ext
  intro p q hpq
  refine Cofan.IsColimit.hom_ext (isColimitCoproductEval K p) _ _ fun i ↦ ?_
  simpa [Cochain.comp_v _ _ _ p p q (add_zero p) hpq] using
    Cochain.congr_v (h i) p q hpq

/-- The cocycles of `M` of all degrees. -/
private abbrev Cycles (M : CochainComplex (ModuleCat.{v} R) ℤ) :=
  Σ n : ℤ, {x : M.X n // M.d n (n + 1) x = 0}

/-- The direct sum of one cell for each cocycle of `M`. -/
private noncomputable def bottom (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ := ∐ fun z : Cycles M ↦ cell (R := R) z.1

/-- The map from the direct sum of cells to `M` that takes each generator to its cocycle. -/
private noncomputable def bottomMap (M : CochainComplex (ModuleCat.{v} R) ℤ) : bottom M ⟶ M :=
  Sigma.desc fun z : Cycles M ↦ fromCell z.1 z.2.1 z.2.2

/-- A cell to attach to `F` along `f : F ⟶ M`: a cocycle `x` of `F` of degree `n + 1` and an element
`y` of `M` whose differential is the image of `x`. -/
private structure Attachment {F M : CochainComplex (ModuleCat.{v} R) ℤ} (f : F ⟶ M) where
  /-- The cocycle has degree `n + 1`. -/
  n : ℤ
  /-- The cocycle to be killed. -/
  x : F.X (n + 1)
  /-- The element whose differential is the image of `x`. -/
  y : M.X n
  /-- `x` is a cocycle. -/
  cycle : F.d (n + 1) (n + 1 + 1) x = 0
  /-- The image of `x` is the differential of `y`. -/
  boundary : f.f (n + 1) x = M.d n (n + 1) y

/-- The direct sum of the cells to be attached to `F`. -/
private noncomputable def attachmentCells {F M : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : F ⟶ M) : CochainComplex (ModuleCat.{v} R) ℤ :=
  ∐ fun z : Attachment f ↦ cell (R := R) (z.n + 1)

/-- The attaching map: the generator of each cell goes to its cocycle in `F`. -/
private noncomputable def attachmentMap {F M : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : F ⟶ M) : attachmentCells f ⟶ F :=
  Sigma.desc fun z : Attachment f ↦ fromCell (z.n + 1) z.x z.cycle

/-- The attaching map on the cell of `z`. -/
private lemma ι_attachmentMap {F M : CochainComplex (ModuleCat.{v} R) ℤ} (f : F ⟶ M)
    (z : Attachment f) :
    Sigma.ι (fun z : Attachment f ↦ cell (R := R) (z.n + 1)) z ≫ attachmentMap f =
      fromCell (z.n + 1) z.x z.cycle := Sigma.ι_comp_desc _ _

/-- The nullhomotopy of the attaching map followed by `f`, given by the elements `y`. -/
private noncomputable def attachmentNullhomotopy {F M : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : F ⟶ M) : Cochain (attachmentCells f) M (-1) :=
  cochainDesc _ fun z : Attachment f ↦ Cochain.fromSingleMk (regularMap z.y) (by lia)

private lemma attachmentNullhomotopy_δ {F M : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : F ⟶ M) :
    δ (-1) 0 (attachmentNullhomotopy f) = Cochain.ofHom (attachmentMap f ≫ f) := by
  apply cochain_ext (fun z : Attachment f ↦ cell (R := R) (z.n + 1))
  intro z
  refine (δ_ofHom_comp _ _ _).symm.trans ((congrArg (δ (-1) 0) (cochainDesc_ι _ _ z)).trans ?_)
  refine Eq.trans ?_ ((congrArg Cochain.ofHom ((Category.assoc _ _ _).symm.trans
    (ι_attachmentMap f z =≫ f))).symm.trans (Cochain.ofHom_comp _ _))
  rw [Cochain.ofHom_comp, fromCell_cochain, ← Cochain.fromSingleMk_postcomp,
    Cochain.δ_fromSingleMk _ _ _ (z.n + 1) (add_zero _)]
  simp [z.boundary]

/-- The complex `F` with all cells attached: the mapping cone of the attaching map. -/
private noncomputable def next {F M : CochainComplex (ModuleCat.{v} R) ℤ} (f : F ⟶ M) :=
  mappingCone (attachmentMap f)

/-- The map to `M` from the complex with the cells attached. -/
private noncomputable def nextMap {F M : CochainComplex (ModuleCat.{v} R) ℤ} (f : F ⟶ M) :
    next f ⟶ M :=
  mappingCone.desc _ (attachmentNullhomotopy f) f (attachmentNullhomotopy_δ f)

/-- The inclusion of `F` in the complex with the cells attached. -/
private noncomputable def nextInclusion {F M : CochainComplex (ModuleCat.{v} R) ℤ} (f : F ⟶ M) :
    F ⟶ next f := mappingCone.inr _

@[local simp] private lemma nextInclusion_nextMap
    {F M : CochainComplex (ModuleCat.{v} R) ℤ} (f : F ⟶ M) :
    nextInclusion f ≫ nextMap f = f := mappingCone.inr_desc _ _ _ _

private theorem moduleCat_exactColimits_nat (R : Type u) [Ring R] :
    HasExactColimitsOfShape ℕ (ModuleCat.{v} R) := by
  have : AB5OfSize.{0, 0} AddCommGrpCat.{v} := AB5OfSize_of_univLE.{0, 0, v, v} _
  exact HasExactColimitsOfShape.domain_of_functor ℕ
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

attribute [local instance] moduleCat_exactColimits_nat

private theorem moduleCat_forget_preservesColimits_nat (R : Type u) [Ring R] :
    Limits.PreservesColimitsOfShape ℕ (forget (ModuleCat.{v} R)) := by
  have : Limits.PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{v}) :=
    Limits.preservesFilteredColimitsOfSize_of_univLE.{v, v, 0, 0} _
  exact inferInstanceAs (PreservesColimitsOfShape ℕ
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ⋙ forget AddCommGrpCat.{v}))

attribute [local instance] moduleCat_forget_preservesColimits_nat

/-- The map out of the colimit is surjective on homology. -/
private theorem homologyMap_desc_surjective {R : Type u} [Ring R]
    {D : ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ} {c : Limits.Cocone D}
    (hepi : ∀ n : ℤ, Epi (HomologicalComplex.homologyMap (c.ι.app 0) n)) {n : ℤ}
    (hfac : ∀ m : ℕ, homologyMap (Limits.colimit.ι D m) n ≫
      homologyMap (Limits.colimit.desc D c) n = homologyMap (c.ι.app m) n) :
    Function.Surjective (homologyMap (Limits.colimit.desc D c) n) := by
  let H : HomologicalComplex (ModuleCat R) (ComplexShape.up ℤ) ⥤ ModuleCat R :=
    HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) n
  intro x
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap (c.ι.app 0) n)).mp (hepi n) x
  exact ⟨H.map (Limits.colimit.ι D 0) y,
    (congrArg (fun f : H.obj (D.obj 0) ⟶ H.obj c.pt ↦ f y) (hfac 0)).trans hy⟩

/-- If each homology class of a term that dies in the cocone point dies in the next term, and the
first term maps onto the homology of the cocone point, then the colimit is quasi-isomorphic to the
cocone point. -/
private theorem quasiIso_of_colimit_kills_kernels {R : Type u} [Ring R]
    (D : ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ) (c : Limits.Cocone D)
    (hepi : ∀ n : ℤ, Epi (HomologicalComplex.homologyMap (c.ι.app 0) n))
    (hkill : ∀ (m : ℕ) (n : ℤ) (x : (D.obj m).homology n),
      HomologicalComplex.homologyMap (c.ι.app m) n x = 0 →
        HomologicalComplex.homologyMap (D.map (homOfLE (Nat.le_succ m))) n x = 0) :
    QuasiIso (Limits.colimit.desc D c) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) n
  have := preservesColimitsOfShape_homologyFunctor (A := ModuleCat.{v} R) (J := ℕ)
    (ComplexShape.up ℤ) n
  have hc : Limits.IsColimit (H.mapCocone (Limits.colimit.cocone D)) :=
    Limits.isColimitOfPreserves H (Limits.colimit.isColimit D)
  have hfac (m : ℕ) : H.map (Limits.colimit.ι D m) ≫ H.map (Limits.colimit.desc D c) =
      H.map (c.ι.app m) := by rw [← H.map_comp, Limits.colimit.ι_desc]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨m, y, hy⟩ := Limits.Concrete.isColimit_exists_rep (D ⋙ H) hc x
    have hy' : H.map (Limits.colimit.ι D m) y = x := hy
    have hz : H.map (c.ι.app m) y = 0 := by
      rw [← hfac]
      change H.map (Limits.colimit.desc D c) (H.map (Limits.colimit.ι D m) y) = 0
      rwa [hy']
    have hk := hkill m n y hz
    change H.map (D.map (homOfLE (Nat.le_succ m))) y = 0 at hk
    have hw := congrArg H.map (Limits.colimit.w D (homOfLE (Nat.le_succ m)))
    rw [H.map_comp] at hw
    rw [← hy', ← hw]
    change H.map (Limits.colimit.ι D (m + 1))
      (H.map (D.map (homOfLE (Nat.le_succ m))) y) = 0
    rw [hk, map_zero]
  · exact homologyMap_desc_surjective hepi hfac

/-- The generator of a cell is sent to a cocycle by any chain map out of the cell. -/
private lemma cell_generator_d_eq_zero {X : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}
    (g : cell (R := R) n ⟶ X) : X.d n (n + 1) (g.f n (cellGenerator n)) = 0 := by
  change (g.f n ≫ X.d n (n + 1)) _ = 0
  rw [g.comm]
  have hd : (cell (R := R) n).d n (n + 1) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
  simp [hd, zero_comp]

private lemma nextInclusion_kills {F M : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : F ⟶ M) (n : ℤ) (x : F.X n) (hx : F.d n (n + 1) x = 0)
    (y : M.X (n - 1)) (hy : f.f n x = M.d (n - 1) n y) :
    ∃ w : (next f).X (n - 1), (next f).d (n - 1) n w = (nextInclusion f).f n x := by
  generalize hm : n - 1 = m at y hy ⊢
  obtain rfl : n = m + 1 := by lia
  let z : Attachment f := ⟨m, x, y, hx, hy⟩
  let g : cell (R := R) (m + 1) ⟶ attachmentCells f :=
    Sigma.ι (fun z : Attachment f ↦ cell (R := R) (z.n + 1)) z
  have hg : g ≫ attachmentMap f = fromCell (m + 1) x hx := ι_attachmentMap f z
  let a := g.f (m + 1) (cellGenerator (m + 1))
  have ha : (attachmentCells f).d (m + 1) (m + 1 + 1) a = 0 := cell_generator_d_eq_zero g
  refine ⟨(mappingCone.inl (attachmentMap f)).v (m + 1) m (by lia) a, ?_⟩
  have h := mappingCone.inl_v_d (attachmentMap f) (m + 1) m (m + 1 + 1)
    (by lia) (by lia)
  have h' : (mappingCone (attachmentMap f)).d m (m + 1)
        ((mappingCone.inl (attachmentMap f)).v (m + 1) m (by lia) a) =
      (mappingCone.inr (attachmentMap f)).f (m + 1) ((attachmentMap f).f (m + 1) a) -
        (mappingCone.inl (attachmentMap f)).v (m + 1 + 1) (m + 1) (by lia)
          ((attachmentCells f).d (m + 1) (m + 1 + 1) a) :=
    congrArg (fun k : (attachmentCells f).X (m + 1) ⟶ (next f).X (m + 1) ↦ k a) h
  have hax : (attachmentMap f).f (m + 1) a = x := by
    have e := congrArg (fun k : cell (m + 1) ⟶ F ↦ k.f (m + 1) (cellGenerator (m + 1))) hg
    simpa [a] using e
  rw [hax, ha, map_zero, sub_zero] at h'
  exact h'

private theorem nextInclusion_kills_homologyKernel
    {F M : CochainComplex (ModuleCat.{v} R) ℤ} (f : F ⟶ M) (n : ℤ)
    (x : F.homology n) (hx : homologyMap f n x = 0) :
    homologyMap (nextInclusion f) n x = 0 := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (F.homologyπ n)).mp inferInstance x
  obtain ⟨y, hy⟩ := (homologyMap_eq_zero_iff f n x z hz).mp hx
  apply (homologyMap_eq_zero_iff _ n x z hz).mpr
  apply nextInclusion_kills f n _ _ y hy.symm
  exact congrArg (fun k : F.cycles n ⟶ F.X (n + 1) ↦ k z) (F.iCycles_d n (n + 1))

/-- Every homology class comes from the bottom complex. -/
private theorem exists_homologyMap_bottomMap_eq {M : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}
    {x : M.homology n} {z : M.cycles n} (hz : M.homologyπ n z = x)
    (hzcycle : M.d n (n + 1) (M.iCycles n z) = 0) :
    ∃ a, homologyMap (bottomMap M) n a = x := by
  let j : Cycles M := ⟨n, M.iCycles n z, hzcycle⟩
  let g : cell (R := R) n ⟶ bottom M :=
    Sigma.ι (fun z : Cycles M ↦ cell (R := R) z.1) j
  have hg : g ≫ bottomMap M = fromCell n (M.iCycles n z) hzcycle :=
    Sigma.ι_comp_desc _ _
  let a := g.f n (cellGenerator n)
  have ha : (bottom M).d n (n + 1) a = 0 := cell_generator_d_eq_zero g
  let c : (bottom M).cycles n :=
    ((bottom M).liftCycles (regularMap a) (n + 1) (by simp) (by simp [ha])) regularOne
  have hc : (bottom M).iCycles n c = a := by
    change (((bottom M).liftCycles _ _ _ _ ≫ (bottom M).iCycles n)) regularOne = a
    rw [liftCycles_i]
    exact regularMap_one a
  refine ⟨(bottom M).homologyπ n c, ?_⟩
  have hcmap : cyclesMap (bottomMap M) n c = z := by
    apply (ModuleCat.mono_iff_injective (M.iCycles n)).mp inferInstance
    have h := congrArg (fun k : (bottom M).cycles n ⟶ M.X n ↦ k c)
      (cyclesMap_i (bottomMap M) n)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hc] at h
    rw [h]
    have h' := congrArg (fun k ↦ k.f n (cellGenerator n)) hg
    change (bottomMap M).f n a = (fromCell n (M.iCycles n z) hzcycle).f n (cellGenerator n) at h'
    exact h'.trans (fromCell_generator _ _ _)
  have h := congrArg (fun k : (bottom M).cycles n ⟶ M.homology n ↦ k c)
    (homologyπ_naturality (bottomMap M) n)
  change homologyMap (bottomMap M) n ((bottom M).homologyπ n c) =
    M.homologyπ n (cyclesMap (bottomMap M) n c) at h
  rw [h, hcmap, hz]

private theorem bottomMap_epi_homology (M : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    Epi (homologyMap (bottomMap M) n) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (M.homologyπ n)).mp inferInstance x
  have hzcycle : M.d n (n + 1) (M.iCycles n z) = 0 :=
    congrArg (fun k : M.cycles n ⟶ M.X (n + 1) ↦ k z) (M.iCycles_d n (n + 1))
  exact exists_homologyMap_bottomMap_eq hz hzcycle

/-- The complexes over `M` obtained by attaching cells repeatedly, starting with the direct sum of
cells. -/
private noncomputable def stages (M : CochainComplex (ModuleCat.{v} R) ℤ) : ℕ → Over M
  | 0 => Over.mk (bottomMap M)
  | p + 1 => Over.mk (nextMap (stages M p).hom)

/-- The inclusion of each stage in the next one. -/
private noncomputable def stageInclusion (M : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℕ) :
    stages M p ⟶ stages M (p + 1) :=
  Over.homMk (nextInclusion (stages M p).hom) (nextInclusion_nextMap _)

/-- The sequence of the stages. -/
private noncomputable def diagram (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  Functor.ofSequence (stageInclusion M) ⋙ Over.forget M

private lemma diagram_map_succ (M : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℕ) :
    (diagram M).map (homOfLE (Nat.le_succ p)) = nextInclusion (stages M p).hom :=
  congrArg (Over.forget M).map (Functor.ofSequence_map_homOfLE_succ (stageInclusion M) p)

/-- The complex `M` as a cocone over the sequence of the stages. -/
private noncomputable def augmentationCocone (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    Cocone (diagram M) where
  pt := M
  ι := NatTrans.ofSequence (fun p ↦ (stages M p).hom) fun p ↦
    (diagram_map_succ M p =≫ _).trans
      ((nextInclusion_nextMap _).trans (Category.comp_id _).symm)

private theorem augmentation_quasiIso (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    QuasiIso (colimit.desc (diagram M) (augmentationCocone M)) := by
  apply quasiIso_of_colimit_kills_kernels
  · exact bottomMap_epi_homology M
  · intro p n x hx
    rw [diagram_map_succ]
    exact nextInclusion_kills_homologyKernel (stages M p).hom n x hx

private theorem nextInclusion_split {F M : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : F ⟶ M) (n : ℤ) : IsSplitMono ((nextInclusion f).f n) :=
  ⟨⟨⟨(mappingCone.snd (attachmentMap f)).v n n (add_zero n),
    mappingCone.inr_f_snd_v _ _⟩⟩⟩

private theorem diagram_map_succ_isSplitMono (M : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℕ)
    (n : ℤ) : IsSplitMono (((diagram M).map (homOfLE (Nat.le_succ p))).f n) := by
  rw [diagram_map_succ]
  exact nextInclusion_split _ n

private theorem diagram_map_injective (M : CochainComplex (ModuleCat.{v} R) ℤ)
    {p q : ℕ} (a : p ⟶ q) (n : ℤ) : Function.Injective (((diagram M).map a).f n) := by
  have h := leOfHom a
  obtain rfl : a = homOfLE h := Subsingleton.elim _ _
  induction q, h using Nat.le_induction with
  | base => simpa using Function.injective_id
  | succ q h ih =>
    have e : homOfLE (h.trans (Nat.le_succ q)) = homOfLE h ≫ homOfLE (Nat.le_succ q) :=
      Subsingleton.elim _ _
    rw [e, Functor.map_comp, HomologicalComplex.comp_f]
    have := diagram_map_succ_isSplitMono M q n
    have hq : Function.Injective (((diagram M).map (homOfLE (Nat.le_succ q))).f n) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    exact hq.comp ih

private theorem colimit_ι_injective (M : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℕ) (n : ℤ) :
    Function.Injective ((colimit.ι (diagram M) p).f n) := by
  let E := HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) n
  have hc := isColimitOfPreserves E (colimit.isColimit (diagram M))
  intro x y hxy
  obtain ⟨q, a, ha⟩ := (hc.eq_iff' x y).mp hxy
  exact diagram_map_injective M a n ha

private theorem colimit_exhaustive (M : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (x : (colimit (diagram M)).X n) :
    ∃ p, ∃ y : ((diagram M).obj p).X n, (colimit.ι (diagram M) p).f n y = x := by
  let E := HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) n
  exact Concrete.isColimit_exists_rep (diagram M ⋙ E)
    (isColimitOfPreserves E (colimit.isColimit (diagram M))) x

/-- The cell of degree `n` is the shift by `-n` of the cell of degree `0`. -/
private noncomputable def cellIso (n : ℤ) :
    cell (R := R) n ≅ (cell (R := R) 0)⟦-n⟧ :=
  ((singleFunctors (ModuleCat.{v} R)).shiftIso (-n) n 0 (neg_add_cancel n)).symm.app _

/-- The category of cochain complexes of modules has coproducts. -/
private local instance hasCoproductsCochainComplex :
    HasCoproducts.{v} (CochainComplex (ModuleCat.{v} R) ℤ) := fun J ↦ by
  have : HasColimitsOfShape (Discrete J) (ModuleCat.{v} R) := inferInstance
  exact ⟨fun F ↦ ⟨⟨⟨_, HomologicalComplex.isColimitCoconeOfHasColimitEval F⟩⟩⟩⟩

/-- A direct sum of cells is a direct sum of shifts of the cell of degree `0`. -/
private noncomputable def cellsIso {I : Type v} (n : I → ℤ) :
    (∐ fun i ↦ cell (R := R) (n i)) ≅ ∐ fun i ↦ (cell (R := R) 0)⟦-n i⟧ :=
  Sigma.mapIso (fun i ↦ cellIso (n i))

/-- The shift by `1` of a direct sum of cells is a direct sum of shifts of the cell of degree `0`.
-/
private noncomputable def shiftedCellsIso {I : Type v} (n : I → ℤ) :
    (∐ fun i ↦ cell (R := R) (n i))⟦(1 : ℤ)⟧ ≅
      ∐ fun i ↦ (cell (R := R) 0)⟦-n i + 1⟧ :=
  PreservesCoproduct.iso (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ ≪≫
    Sigma.mapIso (fun i ↦ (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso (cellIso (n i)) ≪≫
      (shiftFunctorAdd _ (-n i) 1).symm.app _)

private theorem telescope_shortExact (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    (ShortComplex.mk (Telescope.alpha (diagram M)) (Telescope.beta (diagram M))
      (Telescope.alpha_beta (diagram M))).ShortExact := by
  let D := diagram M
  let S := ShortComplex.mk (Telescope.alpha D) (Telescope.beta D) (Telescope.alpha_beta D)
  have hm (n : ℤ) : IsSplitMono ((Telescope.alpha D).f n) := by
    let F := fun p ↦ (D.obj p).X n
    let ι := fun p ↦ (Sigma.ι D.obj p).f n
    let E := HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) n
    have hc : IsColimit (Cofan.mk ((∐ D.obj).X n) ι) :=
      (isColimitMapCoconeCofanMkEquiv E D.obj (Sigma.ι D.obj)).toFun
        (isColimitOfPreserves E (coproductIsCoproduct D.obj))
    apply Telescope.isSplitMono_of_cofan ι hc
      (fun p ↦ (D.map (homOfLE (Nat.le_succ p))).f n)
    · exact fun p ↦ diagram_map_succ_isSplitMono M p n
    · intro p
      exact HomologicalComplex.congr_hom (Telescope.ι_alpha D p) n
  have : Mono S.f := HomologicalComplex.mono_of_mono_f _ (fun n ↦ by
    have := hm n
    infer_instance)
  have hc := Telescope.isCokernel D
  exact { exact := ShortComplex.exact_of_g_is_cokernel S hc
          mono_f := inferInstance
          epi_g := epi_of_isColimit_cofork hc }

/-- The composite of the two maps of each stage is zero. -/
private theorem diagram_map_comp_eq_zero {M : CochainComplex (ModuleCat.{v} R) ℤ} (p : ℕ) :
    (diagram M).map (homOfLE (Nat.le_succ p))
      ≫ (mappingCone.triangleRotateShortComplex (attachmentMap (stages M p).hom)).g = 0 := by
  let D : ℕ ⥤ CochainComplex (ModuleCat R) ℤ := diagram M
  dsimp [D]
  rw [diagram_map_succ]
  exact (mappingCone.triangleRotateShortComplex (attachmentMap (stages M p).hom)).zero

omit [Small.{v, u} R] in
/-- A short exact sequence of complexes and a quasi-isomorphism from its third term give a
distinguished triangle. -/
private theorem exists_distinguished_of_quasiIso
    {S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)} (hS : S.ShortExact)
    {P : CochainComplex (ModuleCat.{v} R) ℤ} (f : S.X₃ ⟶ P) [QuasiIso f] :
    ∃ δ, Triangle.mk (DerivedCategory.Q.map S.f) (DerivedCategory.Q.map (S.g ≫ f)) δ ∈
      distinguishedTriangles := by
  let δ := inv (DerivedCategory.Q.map f) ≫ DerivedCategory.triangleOfSESδ hS
  refine ⟨δ, isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso (DerivedCategory.Q.map f)).symm
    ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine ((DerivedCategory.Q.map_comp S.g f =≫ _).trans (Category.assoc _ _ _)).trans ?_
    exact (_ ≫= IsIso.hom_inv_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (_ ≫= (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_id _).trans (Category.comp_id _)

/-- A stage, the next one, and the shifted complex of attached cells. -/
private noncomputable abbrev stageSequence (M : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) :=
  ShortComplex.mk ((diagram M).map (homOfLE (Nat.le_succ p)))
    (mappingCone.triangleRotateShortComplex (attachmentMap (stages M p).hom)).g
    (diagram_map_comp_eq_zero p)

private theorem shortExact_mk_of_eq {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y Z : C}
    {f f' : X ⟶ Y} (h : f = f') {g : Y ⟶ Z} (w : f ≫ g = 0) (w' : f' ≫ g = 0)
    (hS : (ShortComplex.mk f' g w').ShortExact) : (ShortComplex.mk f g w).ShortExact := by
  subst h
  exact hS

private theorem stageSequence_shortExact (M : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℕ) :
    (stageSequence M p).ShortExact := by
  have h : (mappingCone.triangleRotateShortComplex (attachmentMap (stages M p).hom)).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
      (mappingCone.triangleRotateShortComplexSplitting (attachmentMap (stages M p).hom)
        n).shortExact
  exact shortExact_mk_of_eq (diagram_map_succ M p) _ _ h

/-- The telescope of the stages and `M` form a distinguished triangle. -/
private theorem exists_telescope_distinguished (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    ∃ δ, Triangle.mk (DerivedCategory.Q.map (Telescope.alpha (diagram M)))
      (DerivedCategory.Q.map (Telescope.beta (diagram M) ≫
        colimit.desc (diagram M) (augmentationCocone M))) δ ∈ distinguishedTriangles :=
  have := augmentation_quasiIso M
  exists_distinguished_of_quasiIso (telescope_shortExact M) _

/-- The colimit of the stages, with its filtration, resolves `M`. -/
private noncomputable def splitFilteredFreeResolution (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    SplitFilteredFreeResolution M :=
  let D := diagram M
  { P := colimit D
    f := colimit.desc D (augmentationCocone M)
    quasiIso := augmentation_quasiIso M
    F := D.obj
    inclusion := fun p ↦ D.map (homOfLE (Nat.le_succ p))
    toP := colimit.ι D
    inclusion_toP := fun p ↦ colimit.w D _
    toP_injective := colimit_ι_injective M
    inclusion_split := diagram_map_succ_isSplitMono M
    exhaustive := colimit_exhaustive M
    quotient := fun p ↦ (attachmentCells (stages M p).hom)⟦(1 : ℤ)⟧
    quotientMap := fun p ↦ (stageSequence M p).g
    inclusion_quotientMap := diagram_map_comp_eq_zero
    quotient_shortExact := stageSequence_shortExact M
    bottomShiftIndex := Cycles M
    bottomShiftAmount := fun z ↦ -z.1
    bottomIso := cellsIso (fun z : Cycles M ↦ z.1)
    shiftIndex := fun p ↦ Attachment (stages M p).hom
    shiftAmount := fun p z ↦ -(z.n + 1) + 1
    quotientIso := fun p ↦ shiftedCellsIso (fun z : Attachment (stages M p).hom ↦ z.n + 1)
    telescope := ∐ D.obj
    telescopeIso := Iso.refl _
    alpha := Telescope.alpha D
    beta := Telescope.beta D
    alpha_ι := fun p ↦ by simpa using Telescope.ι_alpha D p
    beta_ι := fun p ↦ by simpa using Telescope.ι_beta D p
    delta := (exists_telescope_distinguished M).choose
    telescope_distinguished := (exists_telescope_distinguished M).choose_spec }

end Resolution

private theorem property_of_splitFilteredFreeResolution
    {R : Type u} [Ring R] [Small.{v} R]
    (hpres : ∀ I : Type v,
      PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := ModuleCat.{v} R)))
    (T : DerivedCategory (ModuleCat.{v} R) → Prop)
    (hsum : ∀ {I : Type v} (K : I → DerivedCategory (ModuleCat.{v} R)) [HasCoproduct K],
      (∀ i, T (K i)) → T (∐ K))
    (htri : ∀ Δ : Triangle (DerivedCategory (ModuleCat.{v} R)),
      Δ ∈ distinguishedTriangles →
        (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧
        (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂))
    (hshift : ∀ k : ℤ, T (((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
      (ModuleCat.of R (Shrink.{v} R)))⟦k⟧))
    {M : CochainComplex (ModuleCat.{v} R) ℤ} (r : SplitFilteredFreeResolution M) :
    T (DerivedCategory.Q.obj M) := by
  have hiso : ∀ {X Y}, (X ≅ Y) → T X → T Y := property_of_iso T htri
  have hcell (I : Type v) (s : I → ℤ) :
      T (DerivedCategory.Q.obj (∐ (fun i : I ↦
        ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj
          (ModuleCat.of R (Shrink.{v} R)))⟦s i⟧))) := by
    have := hpres I
    exact property_map_coproduct DerivedCategory.Q T hiso hsum _ fun i ↦
      hiso ((DerivedCategory.Q.commShiftIso (s i)).app _).symm (hshift (s i))
  have hF : ∀ p, T (DerivedCategory.Q.obj (r.F p)) := by
    intro p
    induction p with
    | zero =>
      exact hiso (DerivedCategory.Q.mapIso r.bottomIso).symm
        (hcell r.bottomShiftIndex r.bottomShiftAmount)
    | succ p hp =>
      have hquot : T (DerivedCategory.Q.obj (r.quotient p)) :=
        hiso (DerivedCategory.Q.mapIso (r.quotientIso p)).symm
          (hcell (r.shiftIndex p) (r.shiftAmount p))
      exact (htri _ (DerivedCategory.triangleOfSES_distinguished
        (r.quotient_shortExact p))).2 hp hquot
  have := hpres (ULift.{v} ℕ)
  have : PreservesColimitsOfShape (Discrete ℕ)
      (DerivedCategory.Q (C := ModuleCat.{v} R)) :=
    preservesColimitsOfShape_of_equiv
      (Discrete.equivalence (Equiv.ulift : ULift.{v} ℕ ≃ ℕ)) _
  have htel : T (DerivedCategory.Q.obj r.telescope) :=
    hiso (DerivedCategory.Q.mapIso r.telescopeIso).symm
      (property_map_coproduct DerivedCategory.Q T hiso hsum r.F hF)
  exact (htri _ r.telescope_distinguished).1 htel htel

private theorem property_of_exists_splitFilteredFreeResolution
    {R : Type u} [Ring R] [Small.{v} R]
    (hpres : ∀ I : Type v,
      PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := ModuleCat.{v} R)))
    (hres : ∀ M : CochainComplex (ModuleCat.{v} R) ℤ,
      Nonempty (SplitFilteredFreeResolution M))
    (T : DerivedCategory (ModuleCat.{v} R) → Prop)
    (hsum : ∀ {I : Type v} (K : I → DerivedCategory (ModuleCat.{v} R)) [HasCoproduct K],
      (∀ i, T (K i)) → T (∐ K))
    (htri : ∀ Δ : Triangle (DerivedCategory (ModuleCat.{v} R)),
      Δ ∈ distinguishedTriangles →
        (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧
        (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂))
    (hshift : ∀ k : ℤ, T (((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
      (ModuleCat.of R (Shrink.{v} R)))⟦k⟧))
    (K : DerivedCategory (ModuleCat.{v} R)) : T K := by
  obtain ⟨r⟩ := hres (DerivedCategory.Q.objPreimage K)
  exact property_of_iso T htri (DerivedCategory.Q.objObjPreimageIso K)
    (property_of_splitFilteredFreeResolution hpres T hsum htri hshift r)

/-- Every complex has a split filtered resolution whose graded pieces are
coproducts of shifts of the ring and whose filtration yields the canonical telescope triangle.
Moreover, a property of objects of `D(R)` that is preserved by coproducts, satisfies
two-out-of-three for distinguished triangles, and holds for every shift of `R`, holds for every
object of `D(R)`. -/
@[stacks 09PB]
theorem property_of_coproducts_of_two_out_of_three_of_shifts {R : Type u} [Ring R]
    [Small.{v} R] :
    (∀ M : CochainComplex (ModuleCat.{v} R) ℤ, Nonempty (SplitFilteredFreeResolution M)) ∧
      ∀ (T : DerivedCategory (ModuleCat.{v} R) → Prop),
        (∀ {I : Type v} (K : I → DerivedCategory (ModuleCat.{v} R)) [HasCoproduct K],
          (∀ i, T (K i)) → T (∐ K)) →
        (∀ (Δ : Triangle (DerivedCategory (ModuleCat.{v} R))),
          Δ ∈ distinguishedTriangles →
            (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧
            (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂) ∧
            (T Δ.obj₂ → T Δ.obj₃ → T Δ.obj₁)) →
        (∀ k : ℤ, T (((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
          (ModuleCat.of R (Shrink.{v} R)))⟦k⟧)) →
        ∀ K, T K := by
  have hres := fun M : CochainComplex (ModuleCat.{v} R) ℤ ↦
    Nonempty.intro (Resolution.splitFilteredFreeResolution M)
  refine ⟨hres, ?_⟩
  intro T hsum htri hshift K
  exact property_of_exists_splitFilteredFreeResolution moduleCat_Q_preservesCoproducts
    hres T hsum (fun Δ hΔ ↦ ⟨(htri Δ hΔ).1, (htri Δ hΔ).2.1⟩) hshift K

end CochainComplex.KFlat

end

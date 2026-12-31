/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Construction
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Preliminaries.DerivedCategories.DistinguishedOfIso

/-!
# Derived Hom maps distinguished triangles to distinguished triangles

The functor `RHom(-, E)` maps a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X[1]` of `D(R)` to a
distinguished triangle `RHom(Z, E) ⟶ RHom(Y, E) ⟶ RHom(X, E) ⟶ RHom(Z, E)[1]`.

## Main definitions

* `DCAG.DerivedHom.derivedHomFunctor`: the functor `RHom(-, E)`.

## Main results

* `DCAG.DerivedHom.exists_distinguished_derivedHom`: the statement on triangles.

## References

* [Stacks Project, Tag 0A64](https://stacks.math.columbia.edu/tag/0A64)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex HomComplex
open DCAG.HomComplex.TensorHomMap (precomp postcomp)

universe u w

namespace DCAG.DerivedHom

variable {R : Type u} [CommRing R]

/-- The functor `X ↦ Hom^•(X, I)` on complexes. -/
private abbrev homComplexFlip (I : CochainComplex (ModuleCat.{u} R) ℤ) :=
  (CategoryTheory.Functor.curry.obj (Model.homComplexFunctor R)).flip.obj I

private lemma homComplexFlip_map_v {X Y I : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y)
    {n : ℤ} (z : Cochain Y I n) (p q : ℤ) (hpq : p + n = q) :
    Cochain.v (((homComplexFlip I).map f.op).f n |>.hom z) p q hpq = f.f p ≫ z.v p q hpq := by
  change (((Cochain.ofHom f).comp z (zero_add n)).comp (Cochain.ofHom (𝟙 I))
    (add_zero n)).v p q hpq = _
  simp

private instance (I : CochainComplex (ModuleCat.{u} R) ℤ) : (homComplexFlip I).Additive where
  map_add {X Y} f g := by
    ext n z
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    refine (homComplexFlip_map_v (f + g).unop z p q hpq).trans (Eq.trans ?_
      congr($(homComplexFlip_map_v f.unop z p q hpq) +
        $(homComplexFlip_map_v g.unop z p q hpq)).symm)
    exact Preadditive.add_comp _ _ _ _ _ _

/-- Precomposition of cochains with maps `X.X p ⟶ Y.X p`, not necessarily a map of complexes. -/
private def cochainPrecomp {X Y I : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : ∀ p, X.X p ⟶ Y.X p) (n : ℤ) : (HomComplexR R Y I).X n ⟶ (HomComplexR R X I).X n :=
  ModuleCat.ofHom
    { toFun := fun z ↦ Cochain.mk (fun p q hpq ↦ f p ≫ z.v p q hpq)
      map_add' := by intros; ext; simp [Preadditive.comp_add]
      map_smul' := by intros; ext; simp }

/-- `Hom^•(-, I)` maps a short complex that splits in each degree to a short exact one. -/
private lemma homComplexFlip_shortExact (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval _ _ n)).Splitting) :
    (S.op.map (homComplexFlip I)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ShortComplex.Splitting.shortExact
      { r := cochainPrecomp (fun p ↦ (σ p).s) n
        s := cochainPrecomp (fun p ↦ (σ p).r) n
        f_r := ?_, s_g := ?_, id := ?_ }
  · ext z
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    refine congr((σ p).s ≫ $(homComplexFlip_map_v S.g z p q hpq)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congr($((σ p).s_g) ≫ _).trans (Category.id_comp _))
  · ext z
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    refine (homComplexFlip_map_v S.f _ p q hpq).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congr($((σ p).f_r) ≫ _).trans (Category.id_comp _))
  · ext z
    change Cochain S.X₂ I n at z
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    let r : S.X₂.X p ⟶ S.X₁.X p := (σ p).r
    let s : S.X₃.X p ⟶ S.X₂.X p := (σ p).s
    have hid : r ≫ S.f.f p + S.g.f p ≫ s = 𝟙 _ := (σ p).id
    refine Eq.trans (b := S.g.f p ≫ s ≫ z.v p q hpq + r ≫ S.f.f p ≫ z.v p q hpq)
      (congrArg₂ (· + ·) (homComplexFlip_map_v S.g _ p q hpq)
        (congrArg (r ≫ ·) (homComplexFlip_map_v S.f z p q hpq))) ?_
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, add_comm, hid]
    exact Category.id_comp _

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] (d : DerivedHomData R)

/-- The functor `RHom(-, E)`.  An abbreviation, so that the lemmas on `d.hom` apply. -/
abbrev derivedHomFunctor (E : DerivedCategory (ModuleCat.{u} R)) :=
  (CategoryTheory.Functor.curry.obj d.hom).flip.obj E

/-- `RHom(X, I)` is `Hom^•(X, I)` for a K-injective complex `I`, naturally in the complex `X`. -/
private def homComplexComparison (I : CochainComplex (ModuleCat.{u} R) ℤ) [I.IsKInjective] :
    DerivedCategory.Q.op ⋙ derivedHomFunctor d (DerivedCategory.Q.obj I) ≅
      homComplexFlip I ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun X ↦ d.homIso X.unop I) fun f ↦ by
    have h := d.homIso_naturality f.unop (𝟙 I)
    rw [CategoryTheory.Functor.map_id] at h
    exact h

private lemma exists_distinguished_derivedHom_of_isKInjective
    (I : CochainComplex (ModuleCat.{u} R) ℤ) [I.IsKInjective]
    (T : Triangle (DerivedCategory (ModuleCat.{u} R))) (hT : T ∈ distTriang _) :
    ∃ δ, Triangle.mk ((derivedHomFunctor d (DerivedCategory.Q.obj I)).map T.mor₂.op)
      ((derivedHomFunctor d (DerivedCategory.Q.obj I)).map T.mor₁.op) δ ∈ distTriang _ := by
  obtain ⟨X, Y, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T.invRotate).mp
    (inv_rot_of_distTriang _ hT)
  let S := mappingCone.triangleRotateShortComplex f
  let σ := mappingCone.triangleRotateShortComplexSplitting f
  let e' : T ≅ DerivedCategory.Q.mapTriangle.obj (triangleOfDegreewiseSplit S σ) :=
    (invRotCompRot.app T).symm ≪≫ (rotate _).mapIso e ≪≫
      DerivedCategory.Q.mapTriangleRotateIso.app (mappingCone.triangle f) ≪≫
      DerivedCategory.Q.mapTriangle.mapIso
        (mappingCone.triangleRotateIsoTriangleOfDegreewiseSplit f)
  let H := derivedHomFunctor d (DerivedCategory.Q.obj I)
  let c := homComplexComparison d I
  have key {A B : DerivedCategory (ModuleCat.{u} R)} {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
      (u : A ⟶ B) (p : DerivedCategory.Q.obj X ⟶ A) (q : DerivedCategory.Q.obj Y ⟶ B)
      (g : X ⟶ Y) (hpq : DerivedCategory.Q.map g ≫ q = p ≫ u) :
      H.map u.op ≫ H.map p.op ≫ c.hom.app (Opposite.op X) =
        (H.map q.op ≫ c.hom.app (Opposite.op Y)) ≫
          DerivedCategory.Q.map ((homComplexFlip I).map g.op) := by
    rw [← Category.assoc, ← H.map_comp, ← op_comp, ← hpq, op_comp, H.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (H.map q.op ≫ ·) (c.hom.naturality g.op)
  exact exists_distinguished_of_iso _ _ _
    (DerivedCategory.triangleOfSES_distinguished (homComplexFlip_shortExact I S σ))
    (H.mapIso (Triangle.π₃.mapIso e').symm.op ≪≫ c.app (Opposite.op S.X₃))
    (H.mapIso (Triangle.π₂.mapIso e').symm.op ≪≫ c.app (Opposite.op S.X₂))
    (H.mapIso (Triangle.π₁.mapIso e').symm.op ≪≫ c.app (Opposite.op S.X₁))
    (key T.mor₂ _ _ S.g e'.inv.comm₂) (key T.mor₁ _ _ S.f e'.inv.comm₁)

/-- If `X ⟶ Y ⟶ Z ⟶ X[1]` is distinguished, then `RHom(Z, E) ⟶ RHom(Y, E) ⟶ RHom(X, E)` is the start
of a distinguished triangle. -/
lemma exists_distinguished_derivedHom (E : DerivedCategory (ModuleCat.{u} R))
    (T : Triangle (DerivedCategory (ModuleCat.{u} R))) (hT : T ∈ distTriang _) :
    ∃ δ, Triangle.mk ((derivedHomFunctor d E).map T.mor₂.op)
      ((derivedHomFunctor d E).map T.mor₁.op) δ ∈ distTriang _ := by
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_kInjective_model E
  obtain ⟨δ, hδ⟩ := exists_distinguished_derivedHom_of_isKInjective d I T hT
  let c := (CategoryTheory.Functor.curry.obj d.hom).flip.mapIso e.symm
  exact exists_distinguished_of_iso _ _ _ hδ (c.app (Opposite.op T.obj₃))
    (c.app (Opposite.op T.obj₂)) (c.app (Opposite.op T.obj₁))
    (c.hom.naturality T.mor₂.op) (c.hom.naturality T.mor₁.op)

end DCAG.DerivedHom

end

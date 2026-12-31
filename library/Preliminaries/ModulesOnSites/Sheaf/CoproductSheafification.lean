/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoproductSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification

/-!
# Coproducts of sheaves of modules

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Limits Opposite DirectSum

noncomputable section

namespace DCAG.SheafOfModules.CoproductSheafification

open FreeSheafification (shf)

universe w v u u'

section General

variable {D : Type*} [Category* D] [HasZeroMorphisms D] {I : Type*} [DecidableEq I] {Z : I → D}

/-- The `i`-th projection of a coproduct: the identity on the `i`-th summand, zero on the others. -/
def cofanProj {c : Cofan Z} (hc : IsColimit c) (i : I) : c.pt ⟶ Z i :=
  Cofan.IsColimit.desc hc (fun j ↦ if h : j = i then eqToHom (congrArg Z h) else 0)

/-- The `i`-th projection is the identity on the `i`-th summand and zero on the others. -/
theorem inj_cofanProj {c : Cofan Z} (hc : IsColimit c) (i j : I) :
    c.inj j ≫ cofanProj hc i = if h : j = i then eqToHom (congrArg Z h) else 0 :=
  Cofan.IsColimit.fac hc _ j

end General

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {I : Type w} [Small.{u} I] (M : I → SheafOfModules.{u} R) [HasCoproduct M]

/-- The coproduct of the underlying presheaves of modules. -/
noncomputable abbrev presCoprod : PresheafOfModules.{u} R.obj := ∐ (fun i ↦ (M i).val)

/-- The morphism from the coproduct of the presheaves to the presheaf of `∐ M`. -/
noncomputable def toCoprod : presCoprod R M ⟶ (∐ M).val :=
  Sigma.desc (fun i ↦ (Sigma.ι M i).val)

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- `toCoprod` respects the inclusions. -/
@[reassoc (attr := simp)]
lemma ι_toCoprod (i : I) :
    Sigma.ι (fun i ↦ (M i).val) i ≫ toCoprod R M = (Sigma.ι M i).val :=
  Sigma.ι_comp_desc _ _

/-- The sheafification of the presheaf of a sheaf of modules `N` is `N`. -/
noncomputable abbrev valIso (N : SheafOfModules.{u} R) : (shf R).obj N.val ≅ N :=
  asIso (EpiMono.counitApp N)

/-- The morphism from the sheafified coproduct of the presheaves to `∐ M`. -/
noncomputable def coprodCompare : (shf R).obj (presCoprod R M) ⟶ ∐ M :=
  (shf R).map (toCoprod R M) ≫ EpiMono.counitApp (∐ M)

/-- `coprodCompare` respects the inclusions. -/
lemma map_ι_coprodCompare (i : I) :
    (shf R).map (Sigma.ι (fun i ↦ (M i).val) i) ≫ coprodCompare R M =
      (valIso R (M i)).hom ≫ Sigma.ι M i := by
  rw [show coprodCompare R M = (shf R).map (toCoprod R M) ≫ EpiMono.counitApp (∐ M) from rfl,
    ← Functor.map_comp_assoc, ι_toCoprod]
  exact EpiMono.counitApp_naturality (Sigma.ι M i)

/-- The inverse of `coprodCompare`. -/
noncomputable def coprodCompareInv : (∐ M) ⟶ (shf R).obj (presCoprod R M) :=
  Sigma.desc (fun i ↦ (valIso R (M i)).inv ≫
    (shf R).map (Sigma.ι (fun i ↦ (M i).val) i))

/-- `coprodCompareInv` respects the inclusions. -/
@[reassoc]
lemma ι_coprodCompareInv (i : I) :
    Sigma.ι M i ≫ coprodCompareInv R M =
      (valIso R (M i)).inv ≫ (shf R).map (Sigma.ι (fun i ↦ (M i).val) i) :=
  Sigma.ι_comp_desc _ _

/-- The coproduct of sheaves of modules is the sheafification of that of the presheaves. -/
instance isIso_coprodCompare : IsIso (coprodCompare R M) := by
  refine ⟨coprodCompareInv R M, ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext
      (isColimitOfHasCoproductOfPreservesColimit (shf R) (fun i ↦ (M i).val)) _ _ fun i ↦ ?_
    rw [cofan_mk_inj, ← Category.assoc, map_ι_coprodCompare, Category.assoc,
      ι_coprodCompareInv, Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [← Category.assoc, ι_coprodCompareInv, Category.assoc, map_ι_coprodCompare,
      Iso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

/-- The sheafification of `toCoprod` is an isomorphism. -/
instance isIso_shf_map_toCoprod : IsIso ((shf R).map (toCoprod R M)) :=
  have : IsIso ((shf R).map (toCoprod R M) ≫ EpiMono.counitApp (∐ M)) := isIso_coprodCompare R M
  IsIso.of_isIso_comp_right _ (EpiMono.counitApp (∐ M))

/-- The morphism from the coproduct of the presheaves to `∐ M` is locally surjective. -/
theorem isLocallySurjective_toCoprod :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map (toCoprod R M)) := by
  have h2 : IsIso ((SheafOfModules.toSheaf R).map ((shf R).map (toCoprod R M))) := inferInstance
  have h3 : IsIso ((presheafToSheaf J AddCommGrpCat.{u}).map
      ((PresheafOfModules.toPresheaf R.obj).map (toCoprod R M))) := h2
  exact (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).1
    (Sheaf.isLocallySurjective_of_iso _)

/-- A section of `∐ M` comes, on a covering sieve, from the coproduct of the presheaves. -/
theorem imageSieve_toCoprod_mem {V : C}
    (s : ToType (((PresheafOfModules.toPresheaf R.obj).obj (∐ M).val).obj (op V))) :
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map (toCoprod R M)) s ∈ J V :=
  have := isLocallySurjective_toCoprod R M
  Presheaf.imageSieve_mem J _ s

/-- An element of a coproduct of modules is a finite sum of images of the inclusions. -/
theorem exists_finset_sum_inj_of_isColimit {A : Type*} [Ring A] {I : Type*}
    {Z : I → ModuleCat.{w} A} {c : Cofan Z} (hc : IsColimit c) (t : c.pt) :
    ∃ (S : Finset I) (y : ∀ i : I, Z i), t = ∑ i ∈ S, (c.inj i).hom (y i) := by
  let p : Submodule A c.pt := ⨆ i, LinearMap.range (c.inj i).hom
  have hp : ModuleCat.ofHom p.mkQ = 0 := Cofan.IsColimit.hom_ext hc _ _ fun i ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero p).2
      (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ t).1
    ((Submodule.Quotient.mk_eq_zero p).1 (ConcreteCategory.congr_hom hp t))
  choose y hy using hf
  exact ⟨f.support, y, Finset.sum_congr rfl fun i _ ↦ (hy i).symm⟩

/-- A section of `∐ M` is, on a covering sieve, a finite sum of sections of the summands. -/
theorem exists_sieve_sum_ι {V : C}
    (s : ToType (((PresheafOfModules.toPresheaf R.obj).obj (∐ M).val).obj (op V))) :
    ∃ T : Sieve V, T ∈ J V ∧ ∀ ⦃W : C⦄ (g : W ⟶ V), T g →
      ∃ (S : Finset I)
        (y : ∀ i : I,
          ToType (((PresheafOfModules.toPresheaf R.obj).obj (M i).val).obj (op W))),
        (((PresheafOfModules.toPresheaf R.obj).obj (∐ M).val).map g.op) s =
          ∑ i ∈ S,
            ((PresheafOfModules.toPresheaf R.obj).map (Sigma.ι M i).val).app (op W) (y i) := by
  classical
  refine ⟨_, imageSieve_toCoprod_mem R M s, fun {W} g hg ↦ ?_⟩
  obtain ⟨t, ht⟩ := hg
  obtain ⟨S, y, hy⟩ := exists_finset_sum_inj_of_isColimit
    (isColimitOfHasCoproductOfPreservesColimit
      (PresheafOfModules.evaluation R.obj (op W)) (fun i ↦ (M i).val))
    (t : ((presCoprod R M).obj (op W) : ModuleCat _))
  refine ⟨S, y, ?_⟩
  rw [← ht]
  have hsum : (t : ((presCoprod R M).obj (op W) : ModuleCat _)) =
      ∑ i ∈ S, ((Sigma.ι (fun k ↦ (M k).val) i).app (op W)).hom (y i) := hy
  rw [show ((PresheafOfModules.toPresheaf R.obj).map (toCoprod R M)).app (op W) t =
      ((toCoprod R M).app (op W)).hom (t : ((presCoprod R M).obj (op W) : ModuleCat _)) from rfl,
    hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (fun f : (M i).val.obj (op W) ⟶ (∐ M).val.obj (op W) ↦ f.hom (y i))
      (congrArg (fun f : (M i).val ⟶ (∐ M).val ↦ f.app (op W)) (ι_toCoprod R M i))

/-- A section of a coproduct of sheaves of modules is, on a covering sieve, a finite sum of sections
of the summands. -/
theorem exists_sieve_sum_inj_of_isColimit {c : Cofan M} (hc : IsColimit c) {V : C}
    (s : ToType (((PresheafOfModules.toPresheaf R.obj).obj c.pt.val).obj (op V))) :
    ∃ T : Sieve V, T ∈ J V ∧ ∀ ⦃W : C⦄ (g : W ⟶ V), T g →
      ∃ (S : Finset I)
        (y : ∀ i : I,
          ToType (((PresheafOfModules.toPresheaf R.obj).obj (M i).val).obj (op W))),
        (((PresheafOfModules.toPresheaf R.obj).obj c.pt.val).map g.op) s =
          ∑ i ∈ S,
            ((PresheafOfModules.toPresheaf R.obj).map (c.inj i).val).app (op W) (y i) := by
  classical
  let e : (∐ M) ≅ c.pt := (coproductIsCoproduct M).coconePointUniqueUpToIso hc
  have hι : ∀ i : I, Sigma.ι M i ≫ e.hom = c.inj i := fun i ↦
    (coproductIsCoproduct M).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
  obtain ⟨T, hT, hsum⟩ := exists_sieve_sum_ι R M
    (((PresheafOfModules.toPresheaf R.obj).map e.inv.val).app (op V) s)
  refine ⟨T, hT, fun {W} g hg ↦ ?_⟩
  obtain ⟨S, y, hy⟩ := hsum g hg
  refine ⟨S, y, ?_⟩
  have hnat := congrArg (fun z ↦ ((PresheafOfModules.toPresheaf R.obj).map e.hom.val).app
    (op W) z) hy
  simp only [map_sum] at hnat
  have hcancel : ((PresheafOfModules.toPresheaf R.obj).map e.hom.val).app (op V)
      (((PresheafOfModules.toPresheaf R.obj).map e.inv.val).app (op V) s) = s := by
    have hid : e.inv.val ≫ e.hom.val = 𝟙 _ := congrArg SheafOfModules.Hom.val e.inv_hom_id
    rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp, hid,
      CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.id_apply]
  have hnatur : ((PresheafOfModules.toPresheaf R.obj).map e.hom.val).app (op W)
        ((((PresheafOfModules.toPresheaf R.obj).obj (∐ M).val).map g.op)
          (((PresheafOfModules.toPresheaf R.obj).map e.inv.val).app (op V) s)) =
      (((PresheafOfModules.toPresheaf R.obj).obj c.pt.val).map g.op) s := by
    have h := ConcreteCategory.congr_hom
      (((PresheafOfModules.toPresheaf R.obj).map e.hom.val).naturality g.op)
      (((PresheafOfModules.toPresheaf R.obj).map e.inv.val).app (op V) s)
    simp only [CategoryTheory.comp_apply] at h
    rw [h, hcancel]
  exact hnatur.symm.trans (hnat.trans (Finset.sum_congr rfl fun i _ ↦
    congrArg (fun f : (M i).val ⟶ c.pt.val ↦
        ((PresheafOfModules.toPresheaf R.obj).map f).app (op W) (y i))
      (congrArg SheafOfModules.Hom.val (hι i))))

end DCAG.SheafOfModules.CoproductSheafification

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/InvertibleObjectsChainPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapsInverseUpToHomotopy
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsLocalPairing
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsClauseThreeToTwo
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect

/-!
# A chain-level tensor pairing of strictly perfect complexes gives paired splittings

Let `(C, O)` be a ringed site and `P`, `P'` complexes of `O`-modules whose terms are direct
summands of finite free modules, and let `W` be an object of `C`. If over `W` the total tensor
complex `Tot(P ⊗ P')` is homotopy equivalent to `O[0]`, then `P` and `P'` carry a paired
splitting over `W`: this is the ring-level structure of invertible objects (Stacks 0FNT) on the
global sections of the localized ringed site `(C/W, O|_W)`, carried back to the sheaves.

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite DCAG.SheafOfModules.DerivedMonoidal DCAG.Cohomology.SiteModules

universe u d

namespace AlgebraicGeometry.RingedSite.InvertibleDerived

variable {Z : RingedSite.{u, u, u}} [HasSheafify Z.J AddCommGrpCat.{u}]
  [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ W : Z.C, HasSheafify (Z.J.over W) AddCommGrpCat.{u}]
  [∀ W : Z.C, (Z.J.over W).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Evaluation of a global section of the localized site at the terminal object. -/
abbrev evalTop {W : Z.C} (r : GammaRing (Z.over W)) : (Z.O.obj.obj (op W) : Type u) :=
  r.1 (op (Over.mk (𝟙 W)))

omit [HasSheafify Z.J AddCommGrpCat.{u}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ W : Z.C, HasSheafify (Z.J.over W) AddCommGrpCat.{u}]
  [∀ W : Z.C, (Z.J.over W).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Restricting the value at the terminal object along `g` is the value at `g`. -/
theorem map_evalTop {W W' : Z.C} (g : W' ⟶ W) (r : GammaRing (Z.over W)) :
    Z.O.obj.map g.op (evalTop r) = r.1 (op (Over.mk g)) :=
  r.2 (Over.homMk g (by simp) : Over.mk g ⟶ Over.mk (𝟙 W)).op

/-- `evalTop` is a ring homomorphism. -/
def evalTopHom (W : Z.C) : GammaRing (Z.over W) →+* (Z.O.obj.obj (op W) : Type u) :=
  globalSectionEvalHom (Z.over W).O (op (Over.mk (𝟙 W)))

omit [HasSheafify Z.J AddCommGrpCat.{u}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ W : Z.C, HasSheafify (Z.J.over W) AddCommGrpCat.{u}]
  [∀ W : Z.C, (Z.J.over W).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Multiplication by a global section of the localized site is, on sections of a restricted
module, multiplication by its value. -/
theorem smul_of_smulHom_eq {W : Z.C} {G : Mod (Z.over W).O} {r : GammaRing (Z.over W)}
    {p : Prop} [Decidable p] (h : smulHom (toGS r) G = if p then 𝟙 _ else 0) {W' : Z.C}
    (g : W' ⟶ W) (m : G.val.obj (op (Over.mk g))) :
    ringSec (r.1 (op (Over.mk g))) • m = if p then m else 0 := by
  refine (congrArg (fun φ : G ⟶ G => φ.val.app (op (Over.mk g)) m) h).trans ?_
  split_ifs <;> rfl

/-- Presheaves of abelian groups on the localized ringed site `Z.over W` admit sheafification. -/
instance hasSheafify_over' (W : Z.C) : HasSheafify (Z.over W).J AddCommGrpCat.{u} :=
  inferInstanceAs (HasSheafify (Z.J.over W) AddCommGrpCat.{u})

/-- On the localized ringed site `Z.over W`, the morphisms of abelian-group presheaves inverted
by sheafification are exactly the locally bijective ones. -/
instance wEqualsLocallyBijective_over' (W : Z.C) :
    (Z.over W).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstanceAs ((Z.J.over W).WEqualsLocallyBijective AddCommGrpCat.{u})

variable (Z) in
/-- Restriction of `O`-modules to the localized ringed site `(C/W, O|_W)`, written with the
structure sheaf of the localized site. -/
abbrev ovF (W : Z.C) : Mod Z.O ⥤ Mod (Z.over W).O :=
  SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) W

/-- Restriction of `O`-modules to the localized ringed site is additive. -/
instance ovF_additive (W : Z.C) : (ovF Z W).Additive :=
  inferInstanceAs
    (SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) W).Additive

/-- Restriction of `O`-modules to the localized ringed site preserves homology of short
complexes. -/
instance ovF_preservesHomology (W : Z.C) : (ovF Z W).PreservesHomology :=
  preservesHomology_overFunctor' (X := Z) W

/-- The restriction of a complex of `O`-modules to the localized ringed site. -/
abbrev restrictMod (E : CochainComplex (Mod Z.O) ℤ) (W : Z.C) :
    CochainComplex (Mod (Z.over W).O) ℤ :=
  ((ovF Z W).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

/-- The cohomology of the restriction is the restriction of the cohomology. -/
def restrictModHomologyIso (E : CochainComplex (Mod Z.O) ℤ) (W : Z.C) (k : ℤ) :
    (restrictMod E W).homology k ≅ (ovF Z W).obj (E.homology k) :=
  (E.sc k).mapHomologyIso (ovF Z W)

/-- An isomorphism of sheaves of modules is bijective on sections. -/
private theorem bijective_val_app_hom {Y : RingedSite.{u, u, u}} {G H : Mod Y.O} (e : G ≅ H)
    (U : Y.Cᵒᵖ) : Function.Bijective (e.hom.val.app U) :=
  ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ U).map e.hom)

/-- A global section acting on a module by `1` or `0` acts the same way on an isomorphic one. -/
private theorem smulHom_eq_ite_of_iso {Y : RingedSite.{u, u, u}} (s : GlobalSection Y)
    {G H : Mod Y.O} (e : G ≅ H) {p : Prop} [Decidable p] (h : smulHom s G = if p then 𝟙 _ else 0) :
    smulHom s H = if p then 𝟙 _ else 0 := by
  have h1 := smulHom_naturality s e.hom
  rw [h] at h1
  rw [← cancel_epi e.hom, h1]
  split_ifs <;> simp

private theorem exists_gen_of_iso_splitObj_restrictMod (E F : CochainComplex (Mod Z.O) ℤ)
    (W : Z.C) (n : ℤ) {r : GammaRing (Z.over W)} (hr : IsIdempotentElem r)
    (ψ : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over W).O).obj
        ((restrictMod E W).homology n)).obj ((restrictMod F W).homology (-n)) ≅
      DCAG.Cohomology.InvertibleDerived.splitObj (C := Mod (Z.over W).O)
        (smulHom (toGS r) (SheafOfModules.unit _))) :
    ∃ t : (pairingTensor E F n).val.obj (op W), ∀ ⦃W' : Z.C⦄ (g : W' ⟶ W),
      Function.Bijective fun c :
          {a : (Z.O.obj.obj (op W') : Type u) // Z.O.obj.map g.op (evalTop r) * a = a} =>
        ringSec c.1 •
          ((pairingTensor E F n).val.map g.op t : (pairingTensor E F n).val.obj (op W')) := by
  let e1 := sheafTensorOverIso Z W (E.homology n) (F.homology (-n))
  let e2 : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over W).O).obj
        ((ovF Z W).obj (E.homology n))).obj ((ovF Z W).obj (F.homology (-n))) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over W).O).obj
        ((restrictMod E W).homology n)).obj ((restrictMod F W).homology (-n)) :=
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over W).O).mapIso
      (restrictModHomologyIso E W n).symm).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over W).O).obj _).mapIso
        (restrictModHomologyIso F W (-n)).symm
  have hs : toGS r * toGS r = toGS r :=
    GlobalSection.ext fun U => congrArg (fun s : GammaRing (Z.over W) => s.1 U) hr.eq
  obtain ⟨t, ht⟩ := exists_gen_of_iso_splitObj (Y := Z.over W) (G := (ovF Z W).obj
    (pairingTensor E F n)) (toGS r) hs (e1 ≪≫ e2 ≪≫ ψ)
    (Over.mk (𝟙 W))
  refine ⟨t, fun W' g => ?_⟩
  let eq : {a : (Z.O.obj.obj (op W') : Type u) // Z.O.obj.map g.op (evalTop r) * a = a} ≃
      {a : ((Z.over W).O.obj.obj (op (Over.mk g)) : Type u) //
        (toGS r).val (op (Over.mk g)) * a = a} :=
    Equiv.subtypeEquivRight fun a ↦ iff_of_eq (congrArg (· * a = a) (map_evalTop ..))
  exact (ht (Over.homMk g (by simp) : Over.mk g ⟶ Over.mk (𝟙 W))).comp eq.bijective

/-- **A chain-level tensor pairing over `W` gives a paired splitting over `W`.** -/
theorem nonempty_pairedSplitting_of_homotopyEquiv (E F : CochainComplex (Mod Z.O) ℤ) (W : Z.C)
    (hE : ∀ i, _root_.IsDirectSummandOfFiniteFree _ ((restrictMod E W).X i))
    (hF : ∀ i, _root_.IsDirectSummandOfFiniteFree _ ((restrictMod F W).X i))
    (a b a' b' : ℤ) (hEz : ∀ i, (i < a ∨ b < i) → IsZero ((restrictMod E W).X i))
    (hFz : ∀ i, (i < a' ∨ b' < i) → IsZero ((restrictMod F W).X i))
    (h : HomotopyEquiv (HomologicalComplex.mapBifunctor (restrictMod E W) (restrictMod F W)
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over W).O) (ComplexShape.up ℤ))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _))) :
    Nonempty (PairedSplitting E F W) := by
  obtain ⟨S, f, fidem, fortho, fzero, fsum, hsE, hsF, faith, pair⟩ :=
    exists_sheaf_splitting (Z.over W) (restrictMod E W) (restrictMod F W) hE hF
      a b a' b' hEz hFz h
  let Θ := fun k => restrictModHomologyIso E W k
  let Θ' := fun k => restrictModHomologyIso F W k
  refine ⟨{ T := S
            f := fun n => evalTop (f n)
            idem := fun n => (fidem n).map (evalTopHom W)
            ortho := fun n m hnm => (map_mul (evalTopHom W) _ _).symm.trans
              ((congrArg (evalTopHom W) (fortho n m hnm)).trans (map_zero _))
            eq_zero := fun n hn =>
              (congrArg (evalTopHom W) (fzero n hn)).trans (map_zero _)
            sum_eq_one := (map_sum (evalTopHom W) _ _).symm.trans
              ((congrArg (evalTopHom W) fsum).trans (map_one _))
            smul := fun n k W' g m => by
              rw [map_evalTop]
              exact smul_of_smulHom_eq (smulHom_eq_ite_of_iso _ (Θ k) (hsE n k)) g m
            faithful := fun W' g t ht => ?_
            smul' := fun n k W' g m => by
              rw [map_evalTop]
              exact smul_of_smulHom_eq (smulHom_eq_ite_of_iso _ (Θ' k) (hsF n k)) g m
            gen := fun n => ?_ }⟩
  · refine faith (W := Over.mk g) t fun k m => ?_
    have h1 := ht k (𝟙 W') ((Θ k).hom.val.app (op (Over.mk g)) m)
    rw [op_id, Z.O.obj.map_id, ConcreteCategory.id_apply] at h1
    refine (bijective_val_app_hom (Θ k) (op (Over.mk g))).1 ?_
    rw [((Θ k).hom.val.app _).hom.map_smul, map_zero]
    exact h1
  · exact exists_gen_of_iso_splitObj_restrictMod E F W n (fidem n) (pair n).some

private theorem nonempty_pairedSplitting_of_isStrictlyPerfect (P P' : CochainComplex (Mod Z.O) ℤ)
    (hP : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) P)
    (hP' : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) P') (W : Z.C)
    (h : HomotopyEquiv (HomologicalComplex.mapBifunctor (restrictMod P W) (restrictMod P' W)
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over W).O) (ComplexShape.up ℤ))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _))) :
    Nonempty (PairedSplitting P P' W) := by
  have : PreservesFiniteColimits (ovF Z W) :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits (R :=
      DCAG.SheafOfModules.Tensor.ringSheaf Z.O) W
  obtain ⟨a, b, hz⟩ := CochainComplex.exists_forall_isZero_X P hP.bounded
  obtain ⟨a', b', hz'⟩ := CochainComplex.exists_forall_isZero_X P' hP'.bounded
  exact nonempty_pairedSplitting_of_homotopyEquiv P P' W
    (fun i => SheafOfModules.isDirectSummandOfFiniteFree_map (ovF Z W) (Iso.refl _) _
      (hP.termDirectSummand i))
    (fun i => SheafOfModules.isDirectSummandOfFiniteFree_map (ovF Z W) (Iso.refl _) _
      (hP'.termDirectSummand i))
    a b a' b' (fun i hi => (ovF Z W).map_isZero (hz i hi))
    (fun i hi => (ovF Z W).map_isZero (hz' i hi)) h

/-- **A derived pairing of strictly perfect complexes gives paired splittings on a covering of
every object.** Let `P`, `P'` be strictly perfect complexes of `O`-modules with `Tot(P ⊗ P')`
isomorphic to `O[0]` in `D(O)`. Then every object of the site has a covering by objects carrying
paired splittings of `P` and `P'`. -/
theorem pairedPresieve_mem (P P' : CochainComplex (Mod Z.O) ℤ)
    (hP : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) P)
    (hP' : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) P')
    [HasDerivedCategory.{d} (Mod Z.O)]
    (γ : DerivedCategory.Q.obj (((DCAG.SheafOfModules.Tensor.tensorComplex Z.O).obj P).obj P') ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))))
    (U : Z.C) : Sieve.generate (pairedPresieve P P' U) ∈ Z.J U := by
  let T := ((DCAG.SheafOfModules.Tensor.tensorComplex Z.O).obj P).obj P'
  let O0 := (HomologicalComplex.single (Mod Z.O) (ComplexShape.up ℤ) 0).obj
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
  let Fo := SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) U
  have hT := DCAG.SheafOfModules.Tensor.isStrictlyPerfect_tensorComplex Z.O P P' hP hP'
  have hO : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) O0 :=
    isStrictlyPerfect_structureSheafComplex Z
  have := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits.{u, u, u, u}
    (R := DCAG.SheafOfModules.Tensor.ringSheaf Z.O) U
  have := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits.{u, u, u, u}
    (R := DCAG.SheafOfModules.Tensor.ringSheaf Z.O) U
  have hTU := SheafOfModules.isStrictlyPerfect_map Fo (Iso.refl _) hT
  have hOU := SheafOfModules.isStrictlyPerfect_map Fo (Iso.refl _) hO
  let : HasDerivedCategory (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf Z.O).over U)) := HasDerivedCategory.standard _
  let φ := (Fo.mapDerivedCategoryFactors.app T).symm ≪≫ Fo.mapDerivedCategory.mapIso γ ≪≫
    Fo.mapDerivedCategoryFactors.app O0
  refine Z.J.superset_covering ?_ (homotopyEquivSieve_mem Z U hTU hOU φ)
  rintro W f ⟨h⟩
  refine ⟨W, 𝟙 W, f, ?_, Category.id_comp f⟩
  let e1 : (restr Z f).obj ((Fo.mapHomologicalComplex (ComplexShape.up ℤ)).obj T) ≅
      ((DCAG.SheafOfModules.Tensor.tensorComplex (Z.O.over W)).obj (restrictMod P W)).obj
        (restrictMod P' W) :=
    restrictComplexOverIso f T ≪≫ tensorComplexOverIso Z W P P'
  let e2 : (restr Z f).obj ((Fo.mapHomologicalComplex (ComplexShape.up ℤ)).obj O0) ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _) :=
    restrictComplexOverIso f O0 ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (ovF Z W) (ComplexShape.up ℤ) 0).app _
  exact nonempty_pairedSplitting_of_isStrictlyPerfect P P' hP hP' W
    ((HomotopyEquiv.ofIso e1.symm).trans (h.trans (HomotopyEquiv.ofIso e2)))

/-! ### Transporting paired splittings -/

/-- A function agreeing pointwise with a composite `e ∘ g` of bijections is bijective. -/
theorem bijective_of_comp_eq {α β γ : Type*} {f : α → γ} {g : α → β} {e : β → γ}
    (he : Function.Bijective e) (hg : Function.Bijective g) (h : ∀ a, f a = e (g a)) :
    Function.Bijective f := by
  rw [funext h]
  exact he.comp hg

/-- An isomorphism of sheaves of modules is bijective on sections. -/
theorem bijective_app_of_iso {Y : RingedSite.{u, u, u}} {G H : Mod Y.O} (e : G ≅ H) (U : Y.Cᵒᵖ) :
    Function.Bijective (e.hom.val.app U) :=
  bijective_val_app_hom e U

/-- A section of a module that acts by `1` or `0` acts in the same way on the image of a section
under an isomorphism. -/
theorem smul_eq_ite_of_iso {Y : RingedSite.{u, u, u}} {G H : Mod Y.O} (e : G ≅ H) {U : Y.C}
    {r : (Y.O.obj.obj (op U) : Type u)} {p : Prop} [Decidable p] (m : H.val.obj (op U))
    (h : ringSec r • e.inv.val.app (op U) m = if p then e.inv.val.app (op U) m else 0) :
    ringSec r • m = if p then m else 0 := by
  have h3 : e.hom.val.app (op U) (e.inv.val.app (op U) m) = m :=
    congrArg (fun φ : H ⟶ H => φ.val.app (op U) m) e.inv_hom_id
  have h2 := congrArg (e.hom.val.app (op U)) h
  rw [(e.hom.val.app _).hom.map_smul, h3] at h2
  refine h2.trans ?_
  split_ifs
  · exact h3
  · exact map_zero _

/-- The generator over the corners of a paired splitting on the localized site descends. -/
theorem PairedSplitting.exists_gen_descend {K K' : CochainComplex (Mod Z.O) ℤ} {V : Z.C}
    {W : Over V}
    {E E' : CochainComplex (Mod (Z.over V).O) ℤ}
    (Θ : ∀ k, E.homology k ≅ (ovF Z V).obj (K.homology k))
    (Θ' : ∀ k, E'.homology k ≅ (ovF Z V).obj (K'.homology k))
    (A : PairedSplitting (X := Z.over V) E E' W) (n : ℤ) :
    ∃ t : (pairingTensor K K' n).val.obj (op W.left), ∀ ⦃W' : Z.C⦄ (g : W' ⟶ W.left),
      Function.Bijective fun c :
          {a : (Z.O.obj.obj (op W') : Type u) // Z.O.obj.map g.op (A.f n) * a = a} =>
        ringSec c.1 •
          ((pairingTensor K K' n).val.map g.op t : (pairingTensor K K' n).val.obj (op W')) := by
  obtain ⟨t, ht⟩ := A.gen n
  let ψ : pairingTensor (X := Z.over V) E E' n ≅
      (ovF Z V).obj (pairingTensor K K' n) :=
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over V).O).mapIso
      (Θ n)).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z.over V).O).obj _).mapIso
        (Θ' (-n)) ≪≫ (sheafTensorOverIso Z V (K.homology n) (K'.homology (-n))).symm
  refine ⟨ψ.hom.val.app (op W) t, fun W' g => ?_⟩
  let g' : Over.mk (g ≫ W.hom) ⟶ W := Over.homMk g
  let eq : {a : (Z.O.obj.obj (op W') : Type u) // Z.O.obj.map g.op (A.f n) * a = a} ≃
      {a : ((Z.over V).O.obj.obj (op (Over.mk (g ≫ W.hom))) : Type u) //
        (Z.over V).O.obj.map g'.op (A.f n) * a = a} := Equiv.subtypeEquivRight fun a => Iff.rfl
  refine bijective_of_comp_eq (bijective_app_of_iso ψ (op (Over.mk (g ≫ W.hom))))
    ((ht g').comp eq.bijective) fun c => ?_
  exact (congrArg (ringSec c.1 • ·)
    (PresheafOfModules.naturality_apply ψ.hom.val g'.op t).symm).trans
    ((ψ.hom.val.app _).hom.map_smul _ _).symm

/-- **A paired splitting on the localized site descends.** A paired splitting over an object `W`
of `C/V` of two complexes on `(C/V, O|_V)` whose cohomology sheaves are those of `K` and `K'`
restricted to `C/V` is a paired splitting of `K` and `K'` over `W.left`. -/
def PairedSplitting.descend {K K' : CochainComplex (Mod Z.O) ℤ} {V : Z.C} {W : Over V}
    {E E' : CochainComplex (Mod (Z.over V).O) ℤ}
    (Θ : ∀ k, E.homology k ≅ (ovF Z V).obj (K.homology k))
    (Θ' : ∀ k, E'.homology k ≅ (ovF Z V).obj (K'.homology k))
    (A : PairedSplitting (X := Z.over V) E E' W) :
    PairedSplitting K K' W.left :=
  { T := A.T
    f := A.f
    idem := A.idem
    ortho := A.ortho
    eq_zero := A.eq_zero
    sum_eq_one := A.sum_eq_one
    smul := fun n k W' g m => smul_eq_ite_of_iso (Θ k)
      (U := Over.mk (g ≫ W.hom)) m
      (A.smul n k (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) _)
    faithful := fun W' g t ht => A.faithful (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) t
      fun k W'' g'' m => by
        refine (bijective_app_of_iso (Θ k) (op W'')).1 ?_
        rw [((Θ k).hom.val.app (op W'')).hom.map_smul, map_zero]
        exact ht k g''.left _
    smul' := fun n k W' g m => smul_eq_ite_of_iso (Θ' k)
      (U := Over.mk (g ≫ W.hom)) m
      (A.smul' n k (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) _)
    gen := A.exists_gen_descend Θ Θ' }

end AlgebraicGeometry.RingedSite.InvertibleDerived

end

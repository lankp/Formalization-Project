/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/FullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.EtaleRestrictionComp
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Pullback

/-!
# Morphisms of descent data on sections over étale charts

Let `g : D ⟶ C` be an étale morphism of algebraic spaces.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSectInv`: the inverse of the identification of
  the sections of `g^*M` with sections of `M`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleForm`: the morphism of the restrictions to
  étale charts given by a morphism `g^*M ⟶ g^*N`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.canonicalComparison_etaleSect`: on sections, the
  canonical comparison is the equality of the two charts.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleForm_compat_of_comparison`: morphisms that
  commute with the canonical comparison agree on sections over the two charts.

## References

* [Stacks, Tag 04W6]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {A C D : AlgebraicSpaces B S hS}

/-- Equal morphisms of modules agree on sections. -/
theorem val_app_congr {X Y : Modules.{u, u} B S hS C.1 C.2} {φ ψ : X ⟶ Y}
    (h : φ = ψ) (U : SmallEtale B S hS C.1) (m : X.val.obj (.op U)) :
    φ.val.app (.op U) m = ψ.val.app (.op U) m :=
  h ▸ rfl

/-- A natural isomorphism of functors of modules, read on sections: its inverse undoes it. -/
theorem natIso_inv_hom_val_app
    {F G : Modules.{u, u} B S hS C.1 C.2 ⥤ Modules.{u, u} B S hS D.1 D.2} (e : F ≅ G)
    (M : Modules.{u, u} B S hS C.1 C.2) (U : SmallEtale B S hS D.1)
    (m : (F.obj M).val.obj (.op U)) :
    (e.inv.app M).val.app (.op U) ((e.hom.app M).val.app (.op U) m) = m :=
  val_app_congr B S hS (e.hom_inv_id_app M) U m

/-- A natural isomorphism of functors of modules, read on sections: it undoes its inverse. -/
theorem natIso_hom_inv_val_app
    {F G : Modules.{u, u} B S hS C.1 C.2 ⥤ Modules.{u, u} B S hS D.1 D.2} (e : F ≅ G)
    (M : Modules.{u, u} B S hS C.1 C.2) (U : SmallEtale B S hS D.1)
    (s : (G.obj M).val.obj (.op U)) :
    (e.hom.app M).val.app (.op U) ((e.inv.app M).val.app (.op U) s) = s :=
  val_app_congr B S hS (e.inv_hom_id_app M) U s

/-- A natural isomorphism of functors of modules, read on sections, is natural in the module. -/
theorem natIso_hom_naturality_val_app
    {F G : Modules.{u, u} B S hS C.1 C.2 ⥤ Modules.{u, u} B S hS D.1 D.2} (e : F ≅ G)
    {M N : Modules.{u, u} B S hS C.1 C.2} (w : M ⟶ N) (U : SmallEtale B S hS D.1)
    (m : (F.obj M).val.obj (.op U)) :
    (e.hom.app N).val.app (.op U) ((F.map w).val.app (.op U) m) =
      ((G.map w).val.app (.op U)) ((e.hom.app M).val.app (.op U) m) :=
  val_app_congr B S hS (e.hom.naturality w) U m

/-- The inverse of the reading of sections of the inverse image along an étale morphism as sections
of the étale restriction ([Stacks, Tag 03LW]): a section of the étale restriction read as a section
of the inverse image. -/
def etaleSectInv (g : D ⟶ C) (hg : IsEtale B S hS g.hom) (M : Modules.{u, u} B S hS C.1 C.2)
    (U : SmallEtale B S hS D.1)
    (s : ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.obj (.op U)) :
    ((modulePullback B S hS g).obj M).val.obj (.op U) :=
  ((modulePullbackIsoEtaleModulePullback B S hS g hg).inv.app M).val.app (.op U) s

/-- Reading a section of an inverse image and reading it back is the identity. -/
theorem etaleSectInv_etaleSect (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS C.1 C.2) (U : SmallEtale B S hS D.1)
    (m : ((modulePullback B S hS g).obj M).val.obj (.op U)) :
    etaleSectInv B S hS g hg M U (etaleSect B S hS g hg M U m) = m := by
  simp only [etaleSect, etaleSectInv,
    natIso_inv_hom_val_app B S hS (modulePullbackIsoEtaleModulePullback B S hS g hg)]

/-- Reading a section of an étale restriction back and reading it again is the identity. -/
theorem etaleSect_etaleSectInv (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS C.1 C.2) (U : SmallEtale B S hS D.1)
    (s : ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.obj (.op U)) :
    etaleSect B S hS g hg M U (etaleSectInv B S hS g hg M U s) = s := by
  simp only [etaleSect, etaleSectInv,
    natIso_hom_inv_val_app B S hS (modulePullbackIsoEtaleModulePullback B S hS g hg)]
  rfl

/-- Reading sections commutes with the inverse image of a morphism of modules. -/
theorem etaleSect_map (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    {M N : Modules.{u, u} B S hS C.1 C.2} (w : M ⟶ N) (U : SmallEtale B S hS D.1)
    (m : ((modulePullback B S hS g).obj M).val.obj (.op U)) :
    etaleSect B S hS g hg N U (((modulePullback B S hS g).map w).val.app (.op U) m) =
      w.val.app (.op ((smallEtalePostcomp B S hS g hg).obj U)) (etaleSect B S hS g hg M U m) :=
  natIso_hom_naturality_val_app B S hS (modulePullbackIsoEtaleModulePullback B S hS g hg) w U m

/-- Reading sections commutes with restriction along a morphism of charts. -/
theorem etaleSect_restrict (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS C.1 C.2) {U U' : SmallEtale B S hS D.1} (c : U' ⟶ U)
    (m : ((modulePullback B S hS g).obj M).val.obj (.op U)) :
    etaleSect B S hS g hg M U' (((modulePullback B S hS g).obj M).val.map c.op m) =
      M.val.map ((smallEtalePostcomp B S hS g hg).map c).op (etaleSect B S hS g hg M U m) :=
  PresheafOfModules.naturality_apply
    ((modulePullbackIsoEtaleModulePullback B S hS g hg).hom.app M).val c.op m

/-- A morphism of the inverse images of two modules along an étale morphism, read as a morphism of
their étale restrictions. -/
def etaleForm (g : D ⟶ C) (hg : IsEtale B S hS g.hom) {M N : Modules.{u, u} B S hS C.1 C.2}
    (w : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N) :
    (etaleModulePullback.{u, u} B S hS g hg).obj M ⟶
      (etaleModulePullback.{u, u} B S hS g hg).obj N :=
  (modulePullbackIsoEtaleModulePullback B S hS g hg).inv.app M ≫ w ≫
    (modulePullbackIsoEtaleModulePullback B S hS g hg).hom.app N

/-- The comparison `modulePullbackIsoEtaleModulePullback` of the inverse image along an étale
morphism with the étale restriction ([Stacks, Tag 03LW]) carries a morphism of inverse images to its
étale form. -/
theorem hom_comp_etaleForm (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    {M N : Modules.{u, u} B S hS C.1 C.2}
    (w : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N) :
    (modulePullbackIsoEtaleModulePullback B S hS g hg).hom.app M ≫ etaleForm B S hS g hg w =
      w ≫ (modulePullbackIsoEtaleModulePullback B S hS g hg).hom.app N := by
  simp [etaleForm]

/-- A morphism of modules whose étale restriction is the étale form of a morphism of inverse images
has that morphism as its inverse image. -/
theorem map_eq_of_etaleForm_eq (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    {M N : Modules.{u, u} B S hS C.1 C.2} (φ : M ⟶ N)
    (w : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    (h : (etaleModulePullback.{u, u} B S hS g hg).map φ = etaleForm B S hS g hg w) :
    (modulePullback B S hS g).map φ = w := by
  have hnat := (modulePullbackIsoEtaleModulePullback B S hS g hg).hom.naturality φ
  rw [h, hom_comp_etaleForm B S hS g hg w] at hnat
  exact (Iso.cancel_iso_hom_right _ _
    ((modulePullbackIsoEtaleModulePullback B S hS g hg).app N)).1 hnat

/-- A composite of morphisms of modules, read on sections. -/
theorem comp_val_app {X Y Z : Modules.{u, u} B S hS D.1 D.2} (x : X ⟶ Y) (y : Y ⟶ Z)
    (U : SmallEtale B S hS D.1) (m : X.val.obj (.op U)) :
    (x ≫ y).val.app (.op U) m = y.val.app (.op U) (x.val.app (.op U) m) :=
  rfl

/-- Reading sections of the étale form of a morphism of inverse images. -/
theorem etaleForm_val_app (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    {M N : Modules.{u, u} B S hS C.1 C.2}
    (w : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    (U : SmallEtale B S hS D.1)
    (m : ((modulePullback B S hS g).obj M).val.obj (.op U)) :
    (etaleForm B S hS g hg w).val.app (.op U) (etaleSect B S hS g hg M U m) =
      etaleSect B S hS g hg N U (w.val.app (.op U) m) := by
  simp only [etaleSect, etaleForm, comp_val_app,
    natIso_inv_hom_val_app B S hS (modulePullbackIsoEtaleModulePullback B S hS g hg)]

/-- A morphism of modules on the small étale site is natural in the chart. -/
theorem val_app_restrict {M' N' : Modules.{u, u} B S hS D.1 D.2} (φ : M' ⟶ N')
    {U U' : SmallEtale B S hS D.1} (c : U' ⟶ U) (t : M'.val.obj (.op U)) :
    φ.val.app (.op U') (M'.val.map c.op t) = N'.val.map c.op (φ.val.app (.op U) t) :=
  PresheafOfModules.naturality_apply φ.val c.op t

/-- Restriction of sections of a module along a composite of two morphisms of charts. -/
theorem val_map_comp {M' : Modules.{u, u} B S hS D.1 D.2}
    {U₁ U₂ U₃ : SmallEtale B S hS D.1} (c : U₁ ⟶ U₂) (d : U₂ ⟶ U₃)
    (t : M'.val.obj (.op U₃)) :
    M'.val.map c.op (M'.val.map d.op t) = M'.val.map (c ≫ d).op t :=
  (M'.val.map_comp_apply d.op c.op t).symm

section Comparison

variable {P Q R : AlgebraicSpaces B S hS}

/-- The reading of a section of an iterated inverse image along two étale morphisms, over a chart,
as a section over the twice composed chart. -/
def etaleSect₂ {P' Q' A' : AlgebraicSpaces B S hS} (c : P' ⟶ Q') (hc : IsEtale B S hS c.hom)
    (g : Q' ⟶ A') (hg : IsEtale B S hS g.hom) (M : Modules.{u, u} B S hS A'.1 A'.2)
    (U : SmallEtale B S hS P'.1)
    (y : ((modulePullback B S hS c).obj ((modulePullback B S hS g).obj M)).val.obj (.op U)) :
    M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj
      ((smallEtalePostcomp B S hS c hc).obj U))) :=
  etaleSect B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U)
    (etaleSect B S hS c hc ((modulePullback B S hS g).obj M) U y)

/-- A natural isomorphism read at a module, on sections. -/
theorem natIso_app_hom_val_app
    {F G : Modules.{u, u} B S hS A.1 A.2 ⥤ Modules.{u, u} B S hS P.1 P.2} (e : F ≅ G)
    (M : Modules.{u, u} B S hS A.1 A.2) (U : SmallEtale B S hS P.1)
    (m : (F.obj M).val.obj (.op U)) :
    ((e.app M).hom).val.app (.op U) m = (e.hom.app M).val.app (.op U) m :=
  rfl

/-- The inverse of a natural isomorphism read at a module, on sections. -/
theorem natIso_app_symm_hom_val_app
    {F G : Modules.{u, u} B S hS A.1 A.2 ⥤ Modules.{u, u} B S hS P.1 P.2} (e : F ≅ G)
    (M : Modules.{u, u} B S hS A.1 A.2) (U : SmallEtale B S hS P.1)
    (s : (G.obj M).val.obj (.op U)) :
    ((e.app M).symm.hom).val.app (.op U) s = (e.inv.app M).val.app (.op U) s :=
  rfl

/-- A transport along an equality of modules, on sections. -/
theorem eqToIso_hom_val_app {Z Z' : Modules.{u, u} B S hS P.1 P.2} (eq : Z = Z')
    (U : SmallEtale B S hS P.1) (m : Z.val.obj (.op U)) :
    ((eqToIso eq).hom).val.app (.op U) m = (eqToHom eq).val.app (.op U) m :=
  rfl

/-- The canonical comparison of the two inverse images of a module on a fibre product,
`canonicalComparison` ([Stacks, Tag 04W5]), read on sections over a chart. -/
theorem canonicalComparison_etaleSect
    (a : P ⟶ Q) (b : P ⟶ R)
    (fi : Q ⟶ A) (fj : R ⟶ A) (h : a ≫ fi = b ≫ fj) (ha : IsEtale B S hS a.hom)
    (hb : IsEtale B S hS b.hom) (hfi : IsEtale B S hS fi.hom) (hfj : IsEtale B S hS fj.hom)
    (hafi : IsEtale B S hS (a ≫ fi).hom) (hbfj : IsEtale B S hS (b ≫ fj).hom)
    (M : Modules.{u, u} B S hS A.1 A.2) (U : SmallEtale B S hS P.1)
    (m : ((modulePullback B S hS a).obj ((modulePullback B S hS fi).obj M)).val.obj (.op U)) :
    etaleSect B S hS fj hfj M ((smallEtalePostcomp B S hS b hb).obj U)
        (etaleSect B S hS b hb ((modulePullback B S hS fj).obj M) U
          ((canonicalComparison a b fi fj h M).hom.val.app (.op U) m)) =
      eqToHom (congrArg (fun V : SmallEtale B S hS A.1 ↦ M.val.presheaf.obj (.op V))
          (smallEtalePostcomp_obj_congr B S hS hafi hbfj h U))
        (etaleSect B S hS fi hfi M ((smallEtalePostcomp B S hS a ha).obj U)
          (etaleSect B S hS a ha ((modulePullback B S hS fi).obj M) U m)) := by
  have step1 : (canonicalComparison a b fi fj h M).hom.val.app (.op U) m =
      (((modulePullbackCompIso B S hS a fi).app M ≪≫
          eqToIso (congrArg (fun r : P ⟶ A ↦ (modulePullback B S hS r).obj M) h) ≪≫
          ((modulePullbackCompIso B S hS b fj).app M).symm).hom).val.app (.op U) m :=
    val_app_congr B S hS (congrArg Iso.hom (canonicalComparison_eq a b fi fj h M)) U m
  rw [step1, trans_hom_val_app, natIso_app_hom_val_app, eqToIso_hom_val_app,
    natIso_app_symm_hom_val_app]
  exact etaleSect_comparisonComposite B S hS a b fi fj h ha hb hfi hfj hafi hbfj M U m

/-- Reading, over a chart, the inverse image along `a` of a morphism of inverse images carried by
the canonical comparison: it is the étale form of that morphism, transported along the equality of
the two composite charts. -/
theorem etaleSect_comparison_map_left
    (a : P ⟶ Q) (b : P ⟶ R)
    (fi : Q ⟶ A) (fj : R ⟶ A) (h : a ≫ fi = b ≫ fj) (ha : IsEtale B S hS a.hom)
    (hb : IsEtale B S hS b.hom) (hfi : IsEtale B S hS fi.hom) (hfj : IsEtale B S hS fj.hom)
    (hafi : IsEtale B S hS (a ≫ fi).hom) (hbfj : IsEtale B S hS (b ≫ fj).hom)
    {M N : Modules.{u, u} B S hS A.1 A.2}
    (w : (modulePullback B S hS fi).obj M ⟶ (modulePullback B S hS fi).obj N)
    (U : SmallEtale B S hS P.1)
    (x : ((modulePullback B S hS a).obj ((modulePullback B S hS fi).obj M)).val.obj (.op U)) :
    etaleSect₂ B S hS b hb fj hfj N U
        ((canonicalComparison a b fi fj h N).hom.val.app (.op U)
          (((modulePullback B S hS a).map w).val.app (.op U) x)) =
      eqToHom (congrArg (fun V : SmallEtale B S hS A.1 ↦ N.val.presheaf.obj (.op V))
          (smallEtalePostcomp_obj_congr B S hS hafi hbfj h U))
        ((etaleForm B S hS fi hfi w).val.app (.op ((smallEtalePostcomp B S hS a ha).obj U))
          (etaleSect₂ B S hS a ha fi hfi M U x)) := by
  rw [etaleSect₂, etaleSect₂]
  rw [canonicalComparison_etaleSect B S hS a b fi fj h ha hb hfi hfj hafi hbfj N U,
    etaleSect_map B S hS a ha w U x,
    ← etaleForm_val_app B S hS fi hfi w ((smallEtalePostcomp B S hS a ha).obj U)
      (etaleSect B S hS a ha ((modulePullback B S hS fi).obj M) U x)]

/-- Reading, over a chart, the inverse image along `b` of a morphism of inverse images after the
canonical comparison: it is the étale form of that morphism applied to the transport. -/
theorem etaleSect_comparison_map_right
    (a : P ⟶ Q) (b : P ⟶ R)
    (fi : Q ⟶ A) (fj : R ⟶ A) (h : a ≫ fi = b ≫ fj) (ha : IsEtale B S hS a.hom)
    (hb : IsEtale B S hS b.hom) (hfi : IsEtale B S hS fi.hom) (hfj : IsEtale B S hS fj.hom)
    (hafi : IsEtale B S hS (a ≫ fi).hom) (hbfj : IsEtale B S hS (b ≫ fj).hom)
    {M N : Modules.{u, u} B S hS A.1 A.2}
    (w : (modulePullback B S hS fj).obj M ⟶ (modulePullback B S hS fj).obj N)
    (U : SmallEtale B S hS P.1)
    (x : ((modulePullback B S hS a).obj ((modulePullback B S hS fi).obj M)).val.obj (.op U)) :
    etaleSect₂ B S hS b hb fj hfj N U
        (((modulePullback B S hS b).map w).val.app (.op U)
          ((canonicalComparison a b fi fj h M).hom.val.app (.op U) x)) =
      (etaleForm B S hS fj hfj w).val.app (.op ((smallEtalePostcomp B S hS b hb).obj U))
        (eqToHom (congrArg (fun V : SmallEtale B S hS A.1 ↦ M.val.presheaf.obj (.op V))
            (smallEtalePostcomp_obj_congr B S hS hafi hbfj h U))
          (etaleSect₂ B S hS a ha fi hfi M U x)) := by
  rw [etaleSect₂, etaleSect₂]
  rw [etaleSect_map B S hS b hb w U
      ((canonicalComparison a b fi fj h M).hom.val.app (.op U) x),
    ← etaleForm_val_app B S hS fj hfj w ((smallEtalePostcomp B S hS b hb).obj U)
      (etaleSect B S hS b hb ((modulePullback B S hS fj).obj M) U
        ((canonicalComparison a b fi fj h M).hom.val.app (.op U) x)),
    canonicalComparison_etaleSect B S hS a b fi fj h ha hb hfi hfj hafi hbfj M U]

/-- The pairwise condition of a descent datum, read on sections over a chart: the two intertwinings
agree elementwise. -/
theorem comparison_val_app_of_naturality (a : P ⟶ Q) (b : P ⟶ R) (fi : Q ⟶ A) (fj : R ⟶ A)
    (h : a ≫ fi = b ≫ fj) {M N : Modules.{u, u} B S hS A.1 A.2}
    (w₁ : (modulePullback B S hS fi).obj M ⟶ (modulePullback B S hS fi).obj N)
    (w₂ : (modulePullback B S hS fj).obj M ⟶ (modulePullback B S hS fj).obj N)
    (hw : (modulePullback B S hS a).map w₁ ≫ (canonicalComparison a b fi fj h N).hom =
      (canonicalComparison a b fi fj h M).hom ≫ (modulePullback B S hS b).map w₂)
    (U : SmallEtale B S hS P.1)
    (x : ((modulePullback B S hS a).obj ((modulePullback B S hS fi).obj M)).val.obj (.op U)) :
    (canonicalComparison a b fi fj h N).hom.val.app (.op U)
        (((modulePullback B S hS a).map w₁).val.app (.op U) x) =
      ((modulePullback B S hS b).map w₂).val.app (.op U)
        ((canonicalComparison a b fi fj h M).hom.val.app (.op U) x) := by
  rw [← comp_val_app, ← comp_val_app]
  exact val_app_congr B S hS hw U x

/-- The pairwise condition of a descent datum, read as a compatibility of étale forms. Two
morphisms of inverse images whose intertwinings by the canonical comparison agree on sections over
a chart have étale forms intertwined by the transport along the equality of the two composite
charts. -/
theorem etaleForm_compat_of_comparison
    (a : P ⟶ Q) (b : P ⟶ R)
    (fi : Q ⟶ A) (fj : R ⟶ A) (h : a ≫ fi = b ≫ fj) (ha : IsEtale B S hS a.hom)
    (hb : IsEtale B S hS b.hom) (hfi : IsEtale B S hS fi.hom) (hfj : IsEtale B S hS fj.hom)
    (hafi : IsEtale B S hS (a ≫ fi).hom) (hbfj : IsEtale B S hS (b ≫ fj).hom)
    {M N : Modules.{u, u} B S hS A.1 A.2}
    (w₁ : (modulePullback B S hS fi).obj M ⟶ (modulePullback B S hS fi).obj N)
    (w₂ : (modulePullback B S hS fj).obj M ⟶ (modulePullback B S hS fj).obj N)
    (U : SmallEtale B S hS P.1)
    (x : ((modulePullback B S hS a).obj ((modulePullback B S hS fi).obj M)).val.obj (.op U))
    (hx : (canonicalComparison a b fi fj h N).hom.val.app (.op U)
        (((modulePullback B S hS a).map w₁).val.app (.op U) x) =
      ((modulePullback B S hS b).map w₂).val.app (.op U)
        ((canonicalComparison a b fi fj h M).hom.val.app (.op U) x)) :
    eqToHom (congrArg (fun V : SmallEtale B S hS A.1 ↦ N.val.presheaf.obj (.op V))
          (smallEtalePostcomp_obj_congr B S hS hafi hbfj h U))
        ((etaleForm B S hS fi hfi w₁).val.app (.op ((smallEtalePostcomp B S hS a ha).obj U))
          (etaleSect₂ B S hS a ha fi hfi M U x)) =
      (etaleForm B S hS fj hfj w₂).val.app (.op ((smallEtalePostcomp B S hS b hb).obj U))
        (eqToHom (congrArg (fun V : SmallEtale B S hS A.1 ↦ M.val.presheaf.obj (.op V))
            (smallEtalePostcomp_obj_congr B S hS hafi hbfj h U))
          (etaleSect₂ B S hS a ha fi hfi M U x)) :=
  ((etaleSect_comparison_map_left B S hS a b fi fj h ha hb hfi hfj hafi hbfj
        w₁ U x).symm.trans
      (congrArg (etaleSect₂ B S hS b hb fj hfj N U) hx)).trans
    (etaleSect_comparison_map_right B S hS a b fi fj h ha hb hfi hfj hafi hbfj w₂ U x)

end Comparison

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- The first projection of a pairwise fibre product of a family of étale morphisms is étale. -/
theorem isEtale_pairFst (hf : ∀ i, IsEtale B S hS (f i).hom) (i j : I) :
    IsEtale B S hS (pairFst B S hS Yi f i j).hom :=
  isEtale_of_isPullback B S hS (pairSnd B S hS Yi f i j) (pairFst B S hS Yi f i j) (f j) (f i)
    (AlgebraicSpaces.isPullback_fiberProduct B S hS (f i) (f j)).flip (hf j)

/-- The second projection of a pairwise fibre product of a family of étale morphisms is étale. -/
theorem isEtale_pairSnd (hf : ∀ i, IsEtale B S hS (f i).hom) (i j : I) :
    IsEtale B S hS (pairSnd B S hS Yi f i j).hom :=
  isEtale_of_isPullback B S hS (pairFst B S hS Yi f i j) (pairSnd B S hS Yi f i j) (f i) (f j)
    (AlgebraicSpaces.isPullback_fiberProduct B S hS (f i) (f j)) (hf i)

variable (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The underlying morphism of the transport along an equality of charts. -/
theorem eqToHom_hom_left {A₁ A₂ : SmallEtale B S hS X.1} (e : A₁ = A₂) :
    (eqToHom e).hom.left =
      eqToHom (congrArg (fun Z : SmallEtale B S hS X.1 ↦ Z.1.left) e) := by
  subst e
  rfl

/-- The underlying morphism of a transport along an equality of charts, followed by a morphism of
charts. -/
theorem eqToHom_comp_hom_left {A₁ A₂ A₃ : SmallEtale B S hS X.1} (e : A₁ = A₂) (c : A₂ ⟶ A₃) :
    (eqToHom e ≫ c).hom.left =
      eqToHom (congrArg (fun Z : SmallEtale B S hS X.1 ↦ Z.1.left) e) ≫ c.hom.left := by
  subst e
  rfl

/-- Restriction of sections along an identity of charts is the identity. -/
private theorem val_map_id_apply (M : Modules.{u, u} B S hS X.1 X.2) {V : SmallEtale B S hS X.1}
    (t : M.val.obj (.op V)) : M.val.map (𝟙 (.op V)) t = t :=
  CategoryTheory.congr_fun (M.val.map_id (.op V)) t

/-- Transport of sections along an equality of charts is restriction along the corresponding
morphism. -/
theorem val_map_eqToHom {V₁ V₂ : SmallEtale B S hS X.1} (e : V₁ = V₂)
    (M : Modules.{u, u} B S hS X.1 X.2) (t : M.val.obj (.op V₁)) :
    M.val.map (eqToHom e.symm).op t =
      eqToHom (congrArg (fun V : SmallEtale B S hS X.1 ↦ M.val.presheaf.obj (.op V)) e) t := by
  subst e
  simp only [eqToHom_refl, op_id]
  exact val_map_id_apply B S hS M t

/-- Transport of sections along an equality of charts undoes restriction along it. -/
theorem val_map_eqToHom_eqToHom {V₁ V₂ : SmallEtale B S hS X.1} (e : V₁ = V₂)
    (M : Modules.{u, u} B S hS X.1 X.2) (t : M.val.obj (.op V₂)) :
    eqToHom (congrArg (fun V : SmallEtale B S hS X.1 ↦ M.val.presheaf.obj (.op V)) e)
        (M.val.map (eqToHom e).op t) = t := by
  subst e
  simp only [eqToHom_refl, op_id]
  exact val_map_id_apply B S hS M t

/-- Restriction of sections along an equality of charts undoes the transport along it. -/
theorem eqToHom_val_map_eqToHom {V₁ V₂ : SmallEtale B S hS X.1} (e : V₁ = V₂)
    (M : Modules.{u, u} B S hS X.1 X.2) (t : M.val.obj (.op V₁)) :
    M.val.map (eqToHom e).op
        (eqToHom (congrArg (fun V : SmallEtale B S hS X.1 ↦ M.val.presheaf.obj (.op V)) e) t) =
      t := by
  subst e
  simp only [eqToHom_refl, op_id]
  exact val_map_id_apply B S hS M t

end AlgebraicGeometry.Space.QuasiCoherentDescent

end

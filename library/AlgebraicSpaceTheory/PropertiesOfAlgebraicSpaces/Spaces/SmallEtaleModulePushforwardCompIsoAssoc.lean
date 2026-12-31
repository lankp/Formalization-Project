/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardCompIsoAssoc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompTransport

/-!
# Associativity of the direct image and the pullback of modules

## Main results

* `CategoryTheory.Functor.cocycle_iso_of_app`: the associativity of isomorphisms of compositions
  follows from that on objects.
* `CategoryTheory.Functor.cocycle_app_of_iso`: the associativity of isomorphisms of compositions, on
  an object.
* `CategoryTheory.Functor.compIsoCongr_cocycle_iso`: the transport `compIsoCongr` preserves the
  associativity of isomorphisms of compositions.
* `AlgebraicGeometry.Space.modulePushforwardCompIso_assoc`: the isomorphisms `g_* f_* ≅ (f ≫ g)_*`
  of direct images of modules are associative.
* `AlgebraicGeometry.Space.modulePullbackCompIso_assoc`: the isomorphisms `f^* g^* ≅ (f ≫ g)^*` of
  pullbacks of modules are associative.
* `AlgebraicGeometry.Space.modulePullbackCompIso_hom_app_assoc`: the same on a module.
* `AlgebraicGeometry.Space.modulePullbackReindex_comp`: the map `modulePullbackReindex` along
  `f ≫ g` is the composition of those along `g` and `f`.
* `AlgebraicGeometry.Space.modulePullbackFlatten_reindex`: the maps `modulePullbackFlatten` and
  `modulePullbackReindex` commute.
* `AlgebraicGeometry.Space.modulePullbackTriangle_assoc`: the isomorphisms `modulePullbackTriangle`
  are associative.
* `AlgebraicGeometry.Space.modulePullbackTriangle_inv_app_assoc`: the equality of
  `modulePullbackTriangle_assoc` for the inverses on a module.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {A₀ : Type u₀} {A₁ : Type u₁} {A₂ : Type u₂} {A₃ : Type u₃}
  [Category.{v₀} A₀] [Category.{v₁} A₁] [Category.{v₂} A₂] [Category.{v₃} A₃]

/-- The associativity of isomorphisms of compositions follows from that on objects. -/
theorem cocycle_iso_of_app {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₂} {r : A₂ ⥤ A₃} {pq : A₀ ⥤ A₂}
    {qr : A₁ ⥤ A₃} {pqr : A₀ ⥤ A₃} (P : p ⋙ q ≅ pq) (Q : q ⋙ r ≅ qr) (PQ : pq ⋙ r ≅ pqr)
    (QR : p ⋙ qr ≅ pqr)
    (hcoc : ∀ N, r.map (P.hom.app N) ≫ PQ.hom.app N = Q.hom.app (p.obj N) ≫ QR.hom.app N) :
    isoWhiskerLeft p Q ≪≫ QR = (associator p q r).symm ≪≫ isoWhiskerRight P r ≪≫ PQ := by
  ext N
  simpa using (hcoc N).symm

/-- The associativity of isomorphisms of compositions, on an object. -/
theorem cocycle_app_of_iso {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₂} {r : A₂ ⥤ A₃} {pq : A₀ ⥤ A₂}
    {qr : A₁ ⥤ A₃} {pqr : A₀ ⥤ A₃} (P : p ⋙ q ≅ pq) (Q : q ⋙ r ≅ qr) (PQ : pq ⋙ r ≅ pqr)
    (QR : p ⋙ qr ≅ pqr)
    (h : isoWhiskerLeft p Q ≪≫ QR = (associator p q r).symm ≪≫ isoWhiskerRight P r ≪≫ PQ)
    (N : A₀) :
    r.map ((P.app N).hom) ≫ (PQ.app N).hom = Q.hom.app (p.obj N) ≫ (QR.app N).hom := by
  have key := NatTrans.congr_app (congrArg Iso.hom h) N
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp] at key
  simpa only [Iso.app_hom] using key.symm

/-- The transport `compIsoCongr` preserves the associativity of isomorphisms of compositions. -/
theorem compIsoCongr_cocycle_iso {p p' : A₀ ⥤ A₁} {q q' : A₁ ⥤ A₂} {r r' : A₂ ⥤ A₃}
    {pq pq' : A₀ ⥤ A₂} {qr qr' : A₁ ⥤ A₃} {pqr pqr' : A₀ ⥤ A₃} (hp : p = p') (hq : q = q')
    (hr : r = r') (hpq : pq = pq') (hqr : qr = qr') (hpqr : pqr = pqr') (P : p ⋙ q ≅ pq)
    (Q : q ⋙ r ≅ qr) (PQ : pq ⋙ r ≅ pqr) (QR : p ⋙ qr ≅ pqr)
    (hcoc : isoWhiskerLeft p Q ≪≫ QR =
      (associator p q r).symm ≪≫ isoWhiskerRight P r ≪≫ PQ) :
    isoWhiskerLeft p' (compIsoCongr hq hr hqr Q) ≪≫ compIsoCongr hp hqr hpqr QR =
      (associator p' q' r').symm ≪≫ isoWhiskerRight (compIsoCongr hp hq hpq P) r' ≪≫
        compIsoCongr hpq hr hpqr PQ := by
  subst hp
  subst hq
  subst hr
  subst hpq
  subst hqr
  subst hpqr
  simpa [compIsoCongr] using hcoc

/-- The statement of `compIsoCongr_cocycle_iso` for isomorphisms equal to transported ones. -/
theorem cocycle_iso_of_eq_compIsoCongr {p p' : A₀ ⥤ A₁} {q q' : A₁ ⥤ A₂} {r r' : A₂ ⥤ A₃}
    {pq pq' : A₀ ⥤ A₂} {qr qr' : A₁ ⥤ A₃} {pqr pqr' : A₀ ⥤ A₃} (hp : p = p') (hq : q = q')
    (hr : r = r') (hpq : pq = pq') (hqr : qr = qr') (hpqr : pqr = pqr') {P : p ⋙ q ≅ pq}
    {Q : q ⋙ r ≅ qr} {PQ : pq ⋙ r ≅ pqr} {QR : p ⋙ qr ≅ pqr} {P' : p' ⋙ q' ≅ pq'}
    {Q' : q' ⋙ r' ≅ qr'} {PQ' : pq' ⋙ r' ≅ pqr'} {QR' : p' ⋙ qr' ≅ pqr'}
    (hP : P' = compIsoCongr hp hq hpq P) (hQ : Q' = compIsoCongr hq hr hqr Q)
    (hPQ : PQ' = compIsoCongr hpq hr hpqr PQ) (hQR : QR' = compIsoCongr hp hqr hpqr QR)
    (hcoc : isoWhiskerLeft p Q ≪≫ QR =
      (associator p q r).symm ≪≫ isoWhiskerRight P r ≪≫ PQ) :
    isoWhiskerLeft p' Q' ≪≫ QR' =
      (associator p' q' r').symm ≪≫ isoWhiskerRight P' r' ≪≫ PQ' := by
  subst hP
  subst hQ
  subst hPQ
  subst hQR
  exact compIsoCongr_cocycle_iso hp hq hr hpq hqr hpqr P Q PQ QR hcoc

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W X Y Z : AlgebraicSpaces B S hS}

/-! ### The two inputs, restated in the `AlgebraicGeometry.Space.Modules` spelling -/

/-- The statement of `pushforwardModules_eq_modulePushforward` for the category `Modules`. -/
theorem pushforwardModules_eq_modulePushforward' (f : X ⟶ Y) :
    @Eq (Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2)
      (smallEtaleRingedToposHom B S hS f).pushforwardModules (modulePushforward B S hS f) :=
  pushforwardModules_eq_modulePushforward B S hS f

/-- The statement of `modulePushforwardCompIso_eq_compIsoCongr` for the category `Modules`. -/
theorem modulePushforwardCompIso_eq_compIsoCongr' (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePushforwardCompIso B S hS f g =
      Functor.compIsoCongr (pushforwardModules_eq_modulePushforward' B S hS f)
        (pushforwardModules_eq_modulePushforward' B S hS g)
        (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g))
        (pushforwardModulesCompAt B S hS f g) :=
  modulePushforwardCompIso_eq_compIsoCongr B S hS f g

/-- The statement of `modulePushforwardCompIso_eq_compIsoCongr'` for `f ≫ g` and `h`, with the
composition `f ≫ g ≫ h`. -/
theorem modulePushforwardCompIso_eq_compIsoCongr_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    modulePushforwardCompIso B S hS (f ≫ g) h =
      Functor.compIsoCongr (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g))
        (pushforwardModules_eq_modulePushforward' B S hS h)
        (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g ≫ h))
        (pushforwardModulesCompAt B S hS (f ≫ g) h) :=
  modulePushforwardCompIso_eq_compIsoCongr' B S hS (f ≫ g) h

/-! ### The associativity coherence of the direct-image comparison -/

/-- The isomorphisms `g_* f_* ≅ (f ≫ g)_*` of direct images of modules are associative. -/
@[stacks 03LU "the associativity of the composition comparison for direct images"]
theorem modulePushforwardCompIso_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    isoWhiskerLeft (modulePushforward B S hS f) (modulePushforwardCompIso B S hS g h) ≪≫
        modulePushforwardCompIso B S hS f (g ≫ h) =
      (associator (modulePushforward B S hS f) (modulePushforward B S hS g)
          (modulePushforward B S hS h)).symm ≪≫
        isoWhiskerRight (modulePushforwardCompIso B S hS f g)
          (modulePushforward B S hS h) ≪≫
        modulePushforwardCompIso B S hS (f ≫ g) h :=
  Functor.cocycle_iso_of_eq_compIsoCongr
    (pushforwardModules_eq_modulePushforward' B S hS f)
    (pushforwardModules_eq_modulePushforward' B S hS g)
    (pushforwardModules_eq_modulePushforward' B S hS h)
    (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g))
    (pushforwardModules_eq_modulePushforward' B S hS (g ≫ h))
    (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g ≫ h))
    (modulePushforwardCompIso_eq_compIsoCongr' B S hS f g)
    (modulePushforwardCompIso_eq_compIsoCongr' B S hS g h)
    (modulePushforwardCompIso_eq_compIsoCongr_assoc B S hS f g h)
    (modulePushforwardCompIso_eq_compIsoCongr' B S hS f (g ≫ h))
    (Functor.cocycle_iso_of_app (pushforwardModulesCompAt B S hS f g)
      (pushforwardModulesCompAt B S hS g h) (pushforwardModulesCompAt B S hS (f ≫ g) h)
      (pushforwardModulesCompAt B S hS f (g ≫ h))
      (pushforwardModulesCompAt_assoc B S hS f g h))

/-! ### The associativity coherence of the inverse-image comparison -/

/-- The isomorphisms `f^* g^* ≅ (f ≫ g)^*` of pullbacks of modules are associative. -/
theorem modulePullbackCompIso_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    isoWhiskerLeft (modulePullback B S hS h) (modulePullbackCompIso B S hS f g) ≪≫
        modulePullbackCompIso B S hS (f ≫ g) h =
      (associator (modulePullback B S hS h) (modulePullback B S hS g)
          (modulePullback B S hS f)).symm ≪≫
        isoWhiskerRight (modulePullbackCompIso B S hS g h) (modulePullback B S hS f) ≪≫
        modulePullbackCompIso B S hS f (g ≫ h) := by
  simp only [modulePullbackCompIso_eq_leftAdjointCompIso]
  exact
    Adjunction.leftAdjointCompIso_assoc (modulePullbackAdjunction B S hS h)
      (modulePullbackAdjunction B S hS g) (modulePullbackAdjunction B S hS f)
      (modulePullbackAdjunction B S hS (g ≫ h)) (modulePullbackAdjunction B S hS (f ≫ g))
      (modulePullbackAdjunction B S hS (f ≫ g ≫ h))
      (modulePushforwardCompIso B S hS g h) (modulePushforwardCompIso B S hS f g)
      (modulePushforwardCompIso B S hS (f ≫ g) h)
      (modulePushforwardCompIso B S hS f (g ≫ h)) (modulePushforwardCompIso_assoc B S hS f g h)

/-- The two isomorphisms `h^* g^* f^* ≅ (f ≫ g ≫ h)^*` are equal. -/
theorem modulePullbackCompIso_hom_app_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (M : Modules.{u, u} B S hS Z.1 Z.2) :
    (modulePullback B S hS f).map ((modulePullbackCompIso B S hS g h).hom.app M) ≫
        (modulePullbackCompIso B S hS f (g ≫ h)).hom.app M =
      (modulePullbackCompIso B S hS f g).hom.app ((modulePullback B S hS h).obj M) ≫
        (modulePullbackCompIso B S hS (f ≫ g) h).hom.app M :=
  Functor.cocycle_app_of_iso _ _ _ _ (modulePullbackCompIso_assoc B S hS f g h) M

/-- The two isomorphisms `(f ≫ g ≫ h)^* ≅ h^* g^* f^*` are equal. -/
theorem modulePullbackCompIso_inv_app_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (M : Modules.{u, u} B S hS Z.1 Z.2) :
    (modulePullbackCompIso B S hS f (g ≫ h)).inv.app M ≫
        (modulePullback B S hS f).map ((modulePullbackCompIso B S hS g h).inv.app M) =
      (modulePullbackCompIso B S hS (f ≫ g) h).inv.app M ≫
        (modulePullbackCompIso B S hS f g).inv.app ((modulePullback B S hS h).obj M) :=
  Iso.inv_comp_inv_eq
    ((modulePullback B S hS f).mapIso ((modulePullbackCompIso B S hS g h).app M))
    ((modulePullbackCompIso B S hS f (g ≫ h)).app M)
    ((modulePullbackCompIso B S hS f g).app ((modulePullback B S hS h).obj M))
    ((modulePullbackCompIso B S hS (f ≫ g) h).app M)
    (modulePullbackCompIso_hom_app_assoc B S hS f g h M)

/-- The map `modulePullbackReindex` along `f ≫ g` is the composition of those along `g` and `f`. -/
theorem modulePullbackReindex_comp {V : AlgebraicSpaces B S hS} (f : V ⟶ W) (g : W ⟶ X)
    {a b : X ⟶ Y}
    {M : Modules.{u, u} B S hS Y.1 Y.2}
    (α : (modulePullback B S hS a).obj M ⟶ (modulePullback B S hS b).obj M) :
    modulePullbackReindex f (modulePullbackReindex g α) =
      modulePullbackReindex (f ≫ g) α := by
  have hn := (modulePullbackCompIso B S hS f g).hom.naturality α
  simp only [Functor.comp_map] at hn
  simp only [modulePullbackReindex, Functor.map_comp, Category.assoc]
  rw [modulePullbackCompIso_hom_app_assoc B S hS f g b M,
    reassoc_of% (modulePullbackCompIso_inv_app_assoc B S hS f g a M), reassoc_of% hn]
  simp

/-- The maps `modulePullbackFlatten` and `modulePullbackReindex` commute. -/
theorem modulePullbackFlatten_reindex {V : AlgebraicSpaces B S hS} (f : V ⟶ W) (g : Y ⟶ Z)
    {a b : W ⟶ Y}
    {M : Modules.{u, u} B S hS Z.1 Z.2}
    (α : (modulePullback B S hS a).obj ((modulePullback B S hS g).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS g).obj M)) :
    modulePullbackFlatten g (modulePullbackReindex f α) =
      modulePullbackReindex f (modulePullbackFlatten g α) := by
  simp only [modulePullbackFlatten, modulePullbackReindex, Functor.map_comp, Category.assoc]
  rw [modulePullbackCompIso_hom_app_assoc B S hS f b g M,
    reassoc_of% (modulePullbackCompIso_inv_app_assoc B S hS f a g M)]

/-! ### The coherence for composites presented as single morphisms -/

/-- The isomorphisms `modulePullbackTriangle` are associative. -/
theorem modulePullbackTriangle_assoc
    {f : W ⟶ X} {g : X ⟶ Y} {p : Y ⟶ Z} {k : W ⟶ Y} {q : X ⟶ Z} {r : W ⟶ Z}
    (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r) :
    modulePullbackTriangle B S hS hkr ≪≫
        isoWhiskerLeft (modulePullback B S hS p) (modulePullbackTriangle B S hS hk) =
      modulePullbackTriangle B S hS hr ≪≫
        isoWhiskerRight (modulePullbackTriangle B S hS hq) (modulePullback B S hS f) ≪≫
        associator (modulePullback B S hS p) (modulePullback B S hS g)
          (modulePullback B S hS f) := by
  subst hk
  subst hq
  have hE : modulePullbackTriangle B S hS hr =
      eqToIso (congrArg (modulePullback B S hS) hkr.symm) ≪≫
        (modulePullbackCompIso B S hS f (g ≫ p)).symm := rfl
  rw [modulePullbackTriangle_eq hkr, hE, modulePullbackTriangle_rfl,
    modulePullbackTriangle_rfl, Iso.trans_assoc, Iso.trans_assoc]
  refine congrArg (fun t ↦ eqToIso (congrArg (modulePullback B S hS) hkr.symm) ≪≫ t) ?_
  have key := modulePullbackCompIso_assoc B S hS f g p
  rw [← Iso.symm_eq_iff] at key
  simpa [Functor.isoWhiskerLeft_symm, Functor.isoWhiskerRight_symm] using key

/-- The equality of `modulePullbackTriangle_assoc` for the inverses on a module. -/
theorem modulePullbackTriangle_inv_app_assoc
    {f : W ⟶ X} {g : X ⟶ Y} {p : Y ⟶ Z} {k : W ⟶ Y} {q : X ⟶ Z} {r : W ⟶ Z}
    (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r)
    (M : Modules.{u, u} B S hS Z.1 Z.2) :
    (modulePullback B S hS f).map ((modulePullbackTriangle B S hS hq).inv.app M) ≫
        (modulePullbackTriangle B S hS hr).inv.app M =
      (modulePullbackTriangle B S hS hk).inv.app ((modulePullback B S hS p).obj M) ≫
        (modulePullbackTriangle B S hS hkr).inv.app M := by
  have key := NatTrans.congr_app
    (congrArg Iso.inv (modulePullbackTriangle_assoc B S hS hk hq hr hkr)) M
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp, Category.assoc] at key
  exact key.symm

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorIndependenceEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TorIndependence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing

/-!
# Tor independence of algebraic spaces is étale local

Let `X` and `Y` be algebraic spaces over an algebraic space `B`.  They are Tor independent over `B`
if and only if `U` and `V` are Tor independent over `W` for every commutative diagram
```
U ⟶ W ⟵ V
↓    ↓    ↓
X ⟶ B ⟵ Y
```
with étale vertical arrows.  One such diagram suffices if `W ⟶ B`, `U ⟶ X ×_B W` and `V ⟶ Y ×_B W`
are étale and surjective.

## Main results

* `AlgebraicGeometry.Space.isEtaleLocalRingMap_etaleLocalRingIsoOfIsEtale_inv`
* `AlgebraicGeometry.Space.torIndependent_comp_of_isEtale_source`
* `AlgebraicGeometry.Space.torIndependent_of_comp_isEtale_base`
* `AlgebraicGeometry.Space.torIndependent_iff_forall_etale_diagram`
* `AlgebraicGeometry.Space.torIndependent_of_isEtale_surjective_diagram`

## References

* [Stacks Project, Tag 08IQ](https://stacks.math.columbia.edu/tag/08IQ)
* [Stacks Project, Tag 08IP](https://stacks.math.columbia.edu/tag/08IP)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 05VN](https://stacks.math.columbia.edu/tag/05VN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The canonical comparison of étale local rings is germwise canonical -/

/-- The isomorphism of étale local rings along an étale morphism `φ` takes the map from the sections
over an étale neighborhood `N` to that from the sections over the image of `N`. -/
public theorem colimit_ι_comp_etaleLocalRingIsoOfIsEtale {Y X : AlgebraicSpaces B S hS}
    (φ : Y ⟶ X) (hφ : IsEtale B S hS φ.hom) (y : GeometricPoint B S hS Y.1)
    (N : SmallEtaleNeighborhood y) :
    colimit.ι (SmallEtaleNeighborhood.sections (x := y)
        (liftedStructurePresheaf B S hS Y.1)) (Opposite.op N) ≫
        (etaleLocalRingIsoOfIsEtale B S hS φ hφ y).hom =
      colimit.ι (SmallEtaleNeighborhood.sections
        (x := geometricPointMap φ.hom y) (liftedStructurePresheaf B S hS X.1))
        (Opposite.op ((SmallEtaleNeighborhood.postcomp B S hS φ hφ y).obj N)) := by
  have := SmallEtaleNeighborhood.initial_postcomp B S hS φ hφ y
  rw [etaleLocalRingIsoOfIsEtale]
  simp only [Iso.trans_hom, HasColimit.ι_isoOfNatIso_hom_assoc,
    Functor.Final.ι_colimitIso_hom, eqToIso.hom, eqToHom_app]
  rfl

/-- The isomorphism of étale local rings along an étale morphism takes the germ of a section over an
étale neighborhood `N` to the germ of the same section over the image of `N`. -/
public theorem etaleLocalRingGerm_comp_etaleLocalRingIsoOfIsEtale
    {Y X : AlgebraicSpaces B S hS} (φ : Y ⟶ X) (hφ : IsEtale B S hS φ.hom)
    (y : GeometricPoint B S hS Y.1) (N : SmallEtaleNeighborhood y) :
    ((etaleLocalRingIsoOfIsEtale B S hS φ hφ y).hom.hom).comp
        (etaleLocalRingGerm B S hS Y.1 y (Opposite.op N)) =
      etaleLocalRingGerm B S hS X.1 (geometricPointMap φ.hom y)
        (Opposite.op ((SmallEtaleNeighborhood.postcomp B S hS φ hφ y).obj N)) :=
  RingHom.ext fun a ↦
    DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom
        (colimit_ι_comp_etaleLocalRingIsoOfIsEtale B S hS φ hφ y N))
      (ULift.up a)

/-- The inverse of the isomorphism of étale local rings along an étale morphism takes the germ of a
section over the image of an étale neighborhood `N` to the germ of the same section over `N`. -/
public theorem etaleLocalRingIsoOfIsEtale_inv_comp_etaleLocalRingGerm
    {Y X : AlgebraicSpaces B S hS} (φ : Y ⟶ X) (hφ : IsEtale B S hS φ.hom)
    (y : GeometricPoint B S hS Y.1) (N : SmallEtaleNeighborhood y) :
    ((etaleLocalRingIsoOfIsEtale B S hS φ hφ y).inv.hom).comp
        (etaleLocalRingGerm B S hS X.1 (geometricPointMap φ.hom y)
          (Opposite.op ((SmallEtaleNeighborhood.postcomp B S hS φ hφ y).obj N))) =
      etaleLocalRingGerm B S hS Y.1 y (Opposite.op N) :=
  RingHom.ext fun a ↦
    DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom
        ((Iso.comp_inv_eq _).mpr
          (colimit_ι_comp_etaleLocalRingIsoOfIsEtale B S hS φ hφ y N).symm))
      (ULift.up a)

/-- The germ of a section does not change when the section is restricted to a smaller étale
neighborhood. -/
public theorem etaleLocalRingGerm_comp_map {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {z : GeometricPoint B S hS F} {N M : SmallEtaleNeighborhood z} (h : N ⟶ M) :
    (etaleLocalRingGerm B S hS F z (Opposite.op N)).comp
        (CommRingCat.Hom.hom (Scheme.Γ.map
          ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map h.hom)).op)) =
      etaleLocalRingGerm B S hS F z (Opposite.op M) :=
  RingHom.ext fun a ↦
    DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom
        (colimit.w (SmallEtaleNeighborhood.sections (x := z)
          (liftedStructurePresheaf B S hS F)) h.op))
      (ULift.up a)

/-- The inverse of the isomorphism of étale local rings along an étale morphism `φ` is a map of
étale local rings induced by `φ`. -/
public theorem isEtaleLocalRingMap_etaleLocalRingIsoOfIsEtale_inv
    {Y X : AlgebraicSpaces B S hS} (φ : Y ⟶ X) (hφ : IsEtale B S hS φ.hom)
    (y : GeometricPoint B S hS Y.1) :
    IsEtaleLocalRingMap φ.hom y (etaleLocalRingIsoOfIsEtale B S hS φ hφ y).inv.hom := by
  intro N M g hover hpoint
  rw [← etaleLocalRingIsoOfIsEtale_inv_comp_etaleLocalRingGerm B S hS φ hφ y N,
    ← etaleLocalRingGerm_comp_map B S hS (F := X.1) (z := geometricPointMap φ.hom y)
      (N := (SmallEtaleNeighborhood.postcomp B S hS φ hφ y).obj N) (M := M)
      { hom := ObjectProperty.homMk (CostructuredArrow.homMk g hover.symm)
        point_comp := hpoint }]
  rfl

/-- The isomorphism of étale local rings along an étale morphism is compatible with equalities of
geometric points. -/
public theorem etaleLocalRingIsoOfIsEtale_congr {Y X : AlgebraicSpaces B S hS} (φ : Y ⟶ X)
    (hφ : IsEtale B S hS φ.hom) {y y' : GeometricPoint B S hS Y.1} (hy : y = y') :
    eqToHom (congrArg (etaleLocalRing B S hS Y.1) hy) ≫
        (etaleLocalRingIsoOfIsEtale B S hS φ hφ y').hom =
      (etaleLocalRingIsoOfIsEtale B S hS φ hφ y).hom ≫
        eqToHom (congrArg (etaleLocalRing B S hS X.1)
          (congrArg (geometricPointMap φ.hom) hy)) := by
  cases hy
  simp

/-! ### Transport of Tor independence along ring isomorphisms -/

/-- Tor independence passes along isomorphisms of the base ring and of the two algebras that are
compatible with the structure maps. -/
private theorem torIndependent_of_ringEquiv
    {R A C R' A' C' : Type v} [CommRing R] [CommRing A] [CommRing C]
    [CommRing R'] [CommRing A'] [CommRing C']
    (f : R →+* A) (g : R →+* C) (f' : R' →+* A') (g' : R' →+* C')
    (eR : R ≃+* R') (eA : A ≃+* A') (eC : C ≃+* C')
    (hA : ∀ r, eA (f r) = f' (eR r))
    (hC : ∀ r, eC (g r) = g' (eR r))
    (h : @RingTheory.TorIndependence.TorIndependent R A C _ _ _
      f.toAlgebra g.toAlgebra) :
    @RingTheory.TorIndependence.TorIndependent R' A' C' _ _ _
      f'.toAlgebra g'.toAlgebra := by
  let : Algebra R A := f.toAlgebra
  let : Algebra R C := g.toAlgebra
  let : Algebra R' A' := f'.toAlgebra
  let : Algebra R' C' := g'.toAlgebra
  rw [RingTheory.TorIndependence.torIndependent_iff_isZero_tor] at h
  rw [RingTheory.TorIndependence.torIndependent_iff_isZero_tor]
  let Fres := ModuleCat.restrictScalars eR.toRingHom
  have mkIso : ∀ {M M' : Type v} [CommRing M] [CommRing M'] [Algebra R M] [Algebra R' M']
      (e : M ≃+* M') (he : ∀ r, e (algebraMap R M r) = algebraMap R' M' (eR r)),
      ModuleCat.of R M ≅ Fres.obj (ModuleCat.of R' M') := fun {M M'} _ _ _ _ e he ↦
    LinearEquiv.toModuleIso (show M ≃ₗ[R] (Fres.obj (ModuleCat.of R' M')) from
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := e.map_add
        map_smul' := fun r a ↦ by
          change e (r • a) = (eR r) • e a
          rw [Algebra.smul_def, Algebra.smul_def, e.map_mul]
          exact congrArg (· * e a) (he r) })
  intro i hi
  apply (RingTheory.TorIndependence.isZero_tor_restrict_iff eR
    (ModuleCat.of R' A') (ModuleCat.of R' C') i).mp
  rw [← (((CategoryTheory.Tor (ModuleCat R) i).mapIso (mkIso eA hA)).app
    (Fres.obj (ModuleCat.of R' C'))).isZero_iff,
    ← (((CategoryTheory.Tor (ModuleCat R) i).obj (ModuleCat.of R A)).mapIso
      (mkIso eC hC)).isZero_iff]
  exact h i hi

/-! ### Tor independence is étale local on the two spaces and on the base -/

/-- Let `φ : Y ⟶ X` be étale.  A map of étale local rings induced by `f` at the image of `y`,
followed by the inverse of the isomorphism along `φ`, is one induced by `φ ≫ f` at `y`. -/
private theorem isEtaleLocalRingMap_comp_iso_inv {Y X : AlgebraicSpaces B S hS}
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (φ : Y ⟶ X) (hφ : IsEtale B S hS φ.hom)
    (y : GeometricPoint B S hS Y.1) (f : X.1 ⟶ Z)
    (ψ : etaleLocalRing B S hS Z (geometricPointMap f (geometricPointMap φ.hom y)) →+*
      etaleLocalRing B S hS X.1 (geometricPointMap φ.hom y))
    (h : IsEtaleLocalRingMap f (geometricPointMap φ.hom y) ψ) :
    IsEtaleLocalRingMap (φ.hom ≫ f) y
      (((etaleLocalRingIsoOfIsEtale B S hS φ hφ y).inv.hom).comp ψ) := by
  intro N M g hover hpoint
  have key := h ((SmallEtaleNeighborhood.postcomp B S hS φ hφ y).obj N) M g
    ((Category.assoc _ _ _).trans hover) hpoint
  rw [← etaleLocalRingIsoOfIsEtale_inv_comp_etaleLocalRingGerm B S hS φ hφ y N]
  exact congrArg
    (RingHom.comp (CommRingCat.Hom.hom (etaleLocalRingIsoOfIsEtale B S hS φ hφ y).inv)) key

/-- Let `c : W ⟶ B` be étale.  A map of étale local rings induced by `u ≫ c`, preceded by the
isomorphism along `c`, is one induced by `u`. -/
private theorem isEtaleLocalRingMap_comp_iso_hom {U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {W Bs : AlgebraicSpaces B S hS} (c : W ⟶ Bs) (hc : IsEtale B S hS c.hom) (u : U ⟶ W.1)
    (ubar : GeometricPoint B S hS U)
    (φ : etaleLocalRing B S hS Bs.1 (geometricPointMap c.hom (geometricPointMap u ubar)) →+*
      etaleLocalRing B S hS U ubar)
    (h : IsEtaleLocalRingMap (u ≫ c.hom) ubar φ) :
    IsEtaleLocalRingMap u ubar
      (φ.comp (etaleLocalRingIsoOfIsEtale B S hS c hc (geometricPointMap u ubar)).hom.hom) := by
  intro N M g hover hpoint
  have key := h N ((SmallEtaleNeighborhood.postcomp B S hS c hc (geometricPointMap u ubar)).obj M)
    g ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c.hom) hover).trans (Category.assoc _ _ _))) hpoint
  exact key.trans (congrArg (RingHom.comp φ)
    (etaleLocalRingGerm_comp_etaleLocalRingIsoOfIsEtale B S hS c hc _ M)).symm

/-- If `X` and `Y` are Tor independent over `B` and `U ⟶ X` and `V ⟶ Y` are étale, then `U` and `V`
are Tor independent over `B`. -/
public theorem torIndependent_comp_of_isEtale_source {Bs X Y U V : AlgebraicSpaces B S hS}
    (fX : X.1 ⟶ Bs.1) (gY : Y.1 ⟶ Bs.1)
    {a : U ⟶ X} (ha : IsEtale B S hS a.hom) {b : V ⟶ Y} (hb : IsEtale B S hS b.hom)
    (h : TorIndependent X.2 Y.2 Bs.2 fX gY) :
    TorIndependent U.2 V.2 Bs.2 (a.hom ≫ fX) (b.hom ≫ gY) := by
  intro ubar vbar hpt
  obtain ⟨φ, ψ, hφ, hψ, htor⟩ := h (geometricPointMap a.hom ubar)
    (geometricPointMap b.hom vbar) hpt
  refine ⟨((etaleLocalRingIsoOfIsEtale B S hS a ha ubar).inv.hom).comp φ,
    ((etaleLocalRingIsoOfIsEtale B S hS b hb vbar).inv.hom).comp ψ,
    isEtaleLocalRingMap_comp_iso_inv B S hS a ha ubar fX φ hφ,
    isEtaleLocalRingMap_comp_iso_inv B S hS b hb vbar gY ψ hψ, ?_⟩
  exact torIndependent_of_ringEquiv _ _ _ _ (RingEquiv.refl _)
      (etaleLocalRingIsoOfIsEtale B S hS a ha ubar).symm.commRingCatIsoToRingEquiv
      (etaleLocalRingIsoOfIsEtale B S hS b hb vbar).symm.commRingCatIsoToRingEquiv
      (fun _ ↦ rfl) (fun _ ↦ rfl) htor

/-- Let `U` and `V` be algebraic spaces over `W` and let `W ⟶ B` be étale.  If `U` and `V` are Tor
independent over `B`, then they are over `W`. -/
public theorem torIndependent_of_comp_isEtale_base {Bs W U V : AlgebraicSpaces B S hS}
    {c : W ⟶ Bs} (hc : IsEtale B S hS c.hom) (uw : U ⟶ W) (vw : V ⟶ W)
    (h : TorIndependent U.2 V.2 Bs.2 (uw.hom ≫ c.hom) (vw.hom ≫ c.hom)) :
    TorIndependent U.2 V.2 W.2 uw.hom vw.hom := by
  intro ubar vbar hpt
  obtain ⟨φ, ψ, hφ, hψ, htor⟩ := h ubar vbar (congrArg (geometricPointMap c.hom) hpt)
  refine ⟨φ.comp
      (etaleLocalRingIsoOfIsEtale B S hS c hc (geometricPointMap uw.hom ubar)).hom.hom,
    ψ.comp
      (etaleLocalRingIsoOfIsEtale B S hS c hc (geometricPointMap vw.hom vbar)).hom.hom,
    isEtaleLocalRingMap_comp_iso_hom B S hS c hc uw.hom ubar φ hφ,
    isEtaleLocalRingMap_comp_iso_hom B S hS c hc vw.hom vbar ψ hψ, ?_⟩
  have hmor : (etaleLocalRingIsoOfIsEtale B S hS c hc
        (geometricPointMap uw.hom ubar)).inv ≫
      eqToHom (congrArg (etaleLocalRing B S hS W.1) hpt) ≫
        (etaleLocalRingIsoOfIsEtale B S hS c hc
          (geometricPointMap vw.hom vbar)).hom =
    eqToHom (congrArg (etaleLocalRing B S hS Bs.1)
      (congrArg (geometricPointMap c.hom) hpt)) := by
    rw [etaleLocalRingIsoOfIsEtale_congr B S hS c hc hpt, Iso.inv_hom_id_assoc]
  refine torIndependent_of_ringEquiv _ _ _ _
    (etaleLocalRingIsoOfIsEtale B S hS c hc
      (geometricPointMap uw.hom ubar)).symm.commRingCatIsoToRingEquiv
    (RingEquiv.refl _) (RingEquiv.refl _) (fun r ↦ ?_) (fun r ↦ ?_) htor
  · exact congrArg φ (DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom
        ((etaleLocalRingIsoOfIsEtale B S hS c hc
          (geometricPointMap uw.hom ubar)).inv_hom_id)) r).symm
  · exact congrArg ψ
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hmor) r).symm

/-! ### Étale diagrams -/

/-- Let `X` and `Y` be algebraic spaces over an algebraic space `B`.  Then `X` and `Y` are Tor
independent over `B` if and only if for every commutative diagram
```
U ⟶ W ⟵ V
↓    ↓    ↓
X ⟶ B ⟵ Y
```
with étale vertical arrows, `U` and `V` are Tor independent over `W`. -/
@[stacks 08IQ "(1) <=> (2)"]
public theorem torIndependent_iff_forall_etale_diagram {Bs X Y : AlgebraicSpaces B S hS}
    (fX : X ⟶ Bs) (gY : Y ⟶ Bs) :
    TorIndependent X.2 Y.2 Bs.2 fX.hom gY.hom ↔
      ∀ (U V W : AlgebraicSpaces B S hS) (a : U ⟶ X) (b : V ⟶ Y) (c : W ⟶ Bs)
        (uw : U ⟶ W) (vw : V ⟶ W), IsEtale B S hS a.hom → IsEtale B S hS b.hom →
        IsEtale B S hS c.hom → uw.hom ≫ c.hom = a.hom ≫ fX.hom →
        vw.hom ≫ c.hom = b.hom ≫ gY.hom → TorIndependent U.2 V.2 W.2 uw.hom vw.hom := by
  constructor
  · intro h U V W a b c uw vw ha hb hc hsq1 hsq2
    refine torIndependent_of_comp_isEtale_base B S hS hc uw vw ?_
    rw [hsq1, hsq2]
    exact torIndependent_comp_of_isEtale_source B S hS fX.hom gY.hom ha hb h
  · intro h
    exact h X Y Bs (𝟙 X) (𝟙 Y) (𝟙 Bs) fX gY
      (isEtale_of_isIso B S hS (𝟙 X.1)) (isEtale_of_isIso B S hS (𝟙 Y.1))
      (isEtale_of_isIso B S hS (𝟙 Bs.1)) (by simp) (by simp)

/-- Transport of an element along an equality of rings and back is the identity. -/
private theorem eqToHom_hom_eqToHom_hom {R₁ R₂ : CommRingCat.{v}} (h : R₁ = R₂) (h' : R₂ = R₁)
    (s : R₁) : (eqToHom h').hom ((eqToHom h).hom s) = s := by
  subst h
  simp

/-- For an isomorphism `e` of rings, `e (e⁻¹ t) = t`. -/
private theorem iso_hom_hom_inv_hom {R₁ R₂ : CommRingCat.{v}} (e : R₁ ≅ R₂) (t : R₂) :
    e.hom.hom (e.inv.hom t) = t := by
  simp

/-- Two transports of an element along equalities of rings are the transport along their composite.
-/
private theorem eqToHom_hom_eqToHom_trans {R₁ R₂ R₃ : CommRingCat.{v}} (h₁ : R₁ = R₂) (h₂ : R₂ = R₃)
    (h : R₁ = R₃) (s : R₁) :
    (eqToHom h₂).hom ((eqToHom h₁).hom s) = (eqToHom h).hom s := by
  subst h₁ h₂
  simp

/-- For an isomorphism `e` of rings, `e⁻¹ (e t) = t`. -/
private theorem iso_inv_hom_hom_hom {R₁ R₂ : CommRingCat.{v}} (e : R₁ ≅ R₂) (t : R₁) :
    e.inv.hom (e.hom.hom t) = t := by
  simp

/-! ### An étale surjective diagram -/

/-- In a cartesian square of presheaves, sections of the two middle terms with the same image come
from a section of the upper left corner. -/
private theorem exists_section_of_isPullback
    {Q Z X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : Q ⟶ Z} {q : Q ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f) (A : BigFppfOver B S hS)
    (vz : Z.obj (Opposite.op A)) (vx : X.obj (Opposite.op A))
    (hval : g.app (Opposite.op A) vz = f.app (Opposite.op A) vx) :
    ∃ vw : Q.obj (Opposite.op A),
      p.app (Opposite.op A) vw = vz ∧ q.app (Opposite.op A) vw = vx := by
  have hcompat : (yonedaEquiv.symm vz : yoneda.obj A ⟶ Z) ≫ g =
      (yonedaEquiv.symm vx : yoneda.obj A ⟶ X) ≫ f := by
    apply (yonedaEquiv (X := A) (F := Y)).injective
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using hval
  refine ⟨yonedaEquiv (sq.lift _ _ hcompat), ?_, ?_⟩
  · have hl := congrArg (fun k : yoneda.obj A ⟶ Z ↦ yonedaEquiv k)
      (sq.lift_fst (yonedaEquiv.symm vz) (yonedaEquiv.symm vx) hcompat)
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using hl
  · have hl := congrArg (fun k : yoneda.obj A ⟶ X ↦ yonedaEquiv k)
      (sq.lift_snd (yonedaEquiv.symm vz) (yonedaEquiv.symm vx) hcompat)
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using hl

/-- In a cartesian square of presheaves, geometric points of the two middle terms with the same
image come from a geometric point of the upper left corner. -/
private theorem exists_geometricPoint_of_isPullback
    {Q Z X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : Q ⟶ Z} {q : Q ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (z : GeometricPoint B S hS Z) (x : GeometricPoint B S hS X)
    (h : geometricPointMap g z = geometricPointMap f x) :
    ∃ w : GeometricPoint B S hS Q,
      geometricPointMap p w = z ∧ geometricPointMap q w = x := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨x, hx⟩ := x
  have hv : FieldValuedPoint.map B S hS Z g z = FieldValuedPoint.map B S hS X f x :=
    congrArg Subtype.val h
  obtain ⟨kz, hcz, tz, vz⟩ := z
  rename_i instz
  obtain ⟨kx, hcx, tx, vx⟩ := x
  rename_i instx
  rw [FieldValuedPoint.mk.injEq] at hv
  obtain rfl : kz = kx := hv.1
  obtain rfl : instz = instx := eq_of_heq hv.2.1
  obtain rfl : hcz = hcx := rfl
  obtain rfl : tz = tx := eq_of_heq hv.2.2.1
  obtain ⟨vw, hw1, hw2⟩ := exists_section_of_isPullback B S hS sq
    (Over.mk (⟨tz⟩ : B.obj hcz ⟶ B.obj hS)) vz vx (eq_of_heq hv.2.2.2)
  refine ⟨⟨⟨kz, hcz, tz, vw⟩, hz⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact congrArg (fun v ↦ (⟨kz, hcz, tz, v⟩ : FieldValuedPoint B S hS Z)) hw1
  · exact congrArg (fun v ↦ (⟨kz, hcz, tz, v⟩ : FieldValuedPoint B S hS X)) hw2

/-- A map of étale local rings induced by `m` is one induced by an equal morphism `m'`. -/
private theorem isEtaleLocalRingMap_of_morphism_eq
    {F H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m m' : F ⟶ H} (hm : m = m')
    (x : GeometricPoint B S hS F)
    (φ : etaleLocalRing B S hS H (geometricPointMap m x) →+* etaleLocalRing B S hS F x)
    (hφ : IsEtaleLocalRingMap m x φ) :
    IsEtaleLocalRingMap m' x (φ.comp (eqToHom (congrArg (etaleLocalRing B S hS H)
      (congrArg (fun k ↦ geometricPointMap k x) hm).symm)).hom) := by
  subst hm
  simpa using hφ

/-- The two composites of a commutative square of algebraic spaces induce the same map of étale
local rings. -/
private theorem etaleLocalRingMap_comp_eq {U W X Bs : AlgebraicSpaces B S hS}
    (uw : U ⟶ W) (c : W ⟶ Bs) (a : U ⟶ X) (fX : X ⟶ Bs) (hsq : uw.hom ≫ c.hom = a.hom ≫ fX.hom)
    (ubar : GeometricPoint B S hS U.1)
    (h : geometricPointMap fX.hom (geometricPointMap a.hom ubar) =
      geometricPointMap c.hom (geometricPointMap uw.hom ubar)) :
    ((etaleLocalRingMap U.2 uw.hom ubar).comp
        (etaleLocalRingMap W.2 c.hom (geometricPointMap uw.hom ubar))).comp
        (eqToHom (congrArg (etaleLocalRing B S hS Bs.1) h)).hom =
      (etaleLocalRingMap U.2 a.hom ubar).comp
        (etaleLocalRingMap X.2 fX.hom (geometricPointMap a.hom ubar)) :=
  (existsUnique_etaleLocalRingMap U.2 (a.hom ≫ fX.hom) ubar).unique
    (isEtaleLocalRingMap_of_morphism_eq B S hS hsq ubar _
      (isEtaleLocalRingMap_comp U.2 W.2 uw.hom c.hom ubar
        (etaleLocalRingMap_isEtaleLocalRingMap U.2 uw.hom ubar)
        (etaleLocalRingMap_isEtaleLocalRingMap W.2 c.hom _)))
    (isEtaleLocalRingMap_comp U.2 X.2 a.hom fX.hom ubar
      (etaleLocalRingMap_isEtaleLocalRingMap U.2 a.hom ubar)
      (etaleLocalRingMap_isEtaleLocalRingMap X.2 fX.hom _))

/-- Let `U ⟶ X ×_B W` be étale and surjective.  Geometric points of `X` and `W` with the same image
in `B` come from a geometric point of `U`. -/
private theorem exists_geometricPoint_of_isEtale_surjective {U X W Bs P : AlgebraicSpaces B S hS}
    {fX : X ⟶ Bs} {c : W ⟶ Bs} {p : P ⟶ X} {q : P ⟶ W} (sq : IsPullback p.hom q.hom fX.hom c.hom)
    (u : U ⟶ P) (hu : IsEtale B S hS u.hom) (hus : IsSurjective B S hS u.hom)
    (x : GeometricPoint B S hS X.1) (w : GeometricPoint B S hS W.1)
    (h : geometricPointMap fX.hom x = geometricPointMap c.hom w) :
    ∃ z : GeometricPoint B S hS U.1,
      geometricPointMap (u ≫ p).hom z = x ∧ geometricPointMap (u ≫ q).hom z = w := by
  obtain ⟨y, hy₁, hy₂⟩ := exists_geometricPoint_of_isPullback B S hS sq x w h
  obtain ⟨z₀, hz₀⟩ := hus y.image
  obtain ⟨z, -, hz⟩ := exists_geometricPoint_lift_of_isEtale B S hS U.2 P.2 u.hom hu y z₀ hz₀
  have hzy : geometricPointMap u.hom z = y := Subtype.ext hz
  subst hzy
  exact ⟨z, hy₁, hy₂⟩

/-- Let `U ⟶ W ⟶ B` and `U ⟶ X ⟶ B` be a commutative square with `U ⟶ X` and `W ⟶ B` étale.  Under
the isomorphisms of étale local rings along the étale morphisms, the map that `U ⟶ W` induces is the
map that `X ⟶ B` induces. -/
private theorem etaleLocalRingIsoOfIsEtale_hom_etaleLocalRingMap {U W X Bs : AlgebraicSpaces B S hS}
    (uw : U ⟶ W) (c : W ⟶ Bs) (a : U ⟶ X) (fX : X ⟶ Bs)
    (hsq : uw.hom ≫ c.hom = a.hom ≫ fX.hom) (hc : IsEtale B S hS c.hom) (ha : IsEtale B S hS a.hom)
    (z : GeometricPoint B S hS U.1)
    (h : geometricPointMap c.hom (geometricPointMap uw.hom z) =
      geometricPointMap fX.hom (geometricPointMap a.hom z))
    (r : etaleLocalRing B S hS W.1 (geometricPointMap uw.hom z)) :
    (etaleLocalRingIsoOfIsEtale B S hS a ha z).hom.hom (etaleLocalRingMap U.2 uw.hom z r) =
      etaleLocalRingMap X.2 fX.hom (geometricPointMap a.hom z)
        ((eqToHom (congrArg (etaleLocalRing B S hS Bs.1) h)).hom
          ((etaleLocalRingIsoOfIsEtale B S hS c hc (geometricPointMap uw.hom z)).hom.hom r)) := by
  have hA := eq_etaleLocalRingMap U.2 a.hom z
    (isEtaleLocalRingMap_etaleLocalRingIsoOfIsEtale_inv B S hS a ha z)
  have hC := eq_etaleLocalRingMap W.2 c.hom (geometricPointMap uw.hom z)
    (isEtaleLocalRingMap_etaleLocalRingIsoOfIsEtale_inv B S hS c hc _)
  have ht := DFunLike.congr_fun (etaleLocalRingMap_comp_eq B S hS uw c a fX hsq z h.symm)
    ((eqToHom (congrArg (etaleLocalRing B S hS Bs.1) h)).hom
      ((etaleLocalRingIsoOfIsEtale B S hS c hc (geometricPointMap uw.hom z)).hom.hom r))
  simp only [RingHom.comp_apply] at ht
  rw [eqToHom_hom_eqToHom_hom, ← hC, iso_inv_hom_hom_hom, ← hA] at ht
  rw [ht]
  exact iso_hom_hom_inv_hom (etaleLocalRingIsoOfIsEtale B S hS a ha z) _

/-- The statement of `etaleLocalRingIsoOfIsEtale_hom_etaleLocalRingMap` for a geometric point `w` of
`W` equal to the image of `z`. -/
private theorem etaleLocalRingIsoOfIsEtale_hom_etaleLocalRingMap_eqToHom
    {U W X Bs : AlgebraicSpaces B S hS} (uw : U ⟶ W) (c : W ⟶ Bs) (a : U ⟶ X) (fX : X ⟶ Bs)
    (hsq : uw.hom ≫ c.hom = a.hom ≫ fX.hom) (hc : IsEtale B S hS c.hom) (ha : IsEtale B S hS a.hom)
    (z : GeometricPoint B S hS U.1) (w : GeometricPoint B S hS W.1)
    (hw : w = geometricPointMap uw.hom z)
    (h : geometricPointMap c.hom w = geometricPointMap fX.hom (geometricPointMap a.hom z))
    (r : etaleLocalRing B S hS W.1 w) :
    (etaleLocalRingIsoOfIsEtale B S hS a ha z).hom.hom (etaleLocalRingMap U.2 uw.hom z
        ((eqToHom (congrArg (etaleLocalRing B S hS W.1) hw)).hom r)) =
      etaleLocalRingMap X.2 fX.hom (geometricPointMap a.hom z)
        ((eqToHom (congrArg (etaleLocalRing B S hS Bs.1) h)).hom
          ((etaleLocalRingIsoOfIsEtale B S hS c hc w).hom.hom r)) := by
  subst hw
  exact etaleLocalRingIsoOfIsEtale_hom_etaleLocalRingMap B S hS uw c a fX hsq hc ha z h r

/-- Let `X` and `Y` be algebraic spaces over an algebraic space `B`, and let
```
U ⟶ W ⟵ V
↓    ↓    ↓
X ⟶ B ⟵ Y
```
be a commutative diagram with étale vertical arrows such that `W ⟶ B` is surjective and `U ⟶ X ×_B
W` and `V ⟶ Y ×_B W` are étale and surjective.  If `U` and `V` are Tor independent over `W`, then
`X` and `Y` are Tor independent over `B`. -/
@[stacks 08IQ "(3) => (1)"]
public theorem torIndependent_of_isEtale_surjective_diagram
    {Bs X Y U V W PX PY : AlgebraicSpaces B S hS}
    (fX : X ⟶ Bs) (gY : Y ⟶ Bs) (c : W ⟶ Bs)
    (a : U ⟶ X) (uw : U ⟶ W) (b : V ⟶ Y) (vw : V ⟶ W)
    (pX : PX ⟶ X) (pW : PX ⟶ W) (qY : PY ⟶ Y) (qW : PY ⟶ W)
    (u' : U ⟶ PX) (v' : V ⟶ PY)
    (sqX : IsPullback pX.hom pW.hom fX.hom c.hom)
    (sqY : IsPullback qY.hom qW.hom gY.hom c.hom)
    (hu'X : u' ≫ pX = a) (hu'W : u' ≫ pW = uw)
    (hv'Y : v' ≫ qY = b) (hv'W : v' ≫ qW = vw)
    (hcEtale : IsEtale B S hS c.hom) (hcSurj : IsSurjective B S hS c.hom)
    (haEtale : IsEtale B S hS a.hom) (hbEtale : IsEtale B S hS b.hom)
    (huEtale : IsEtale B S hS u'.hom) (huSurj : IsSurjective B S hS u'.hom)
    (hvEtale : IsEtale B S hS v'.hom) (hvSurj : IsSurjective B S hS v'.hom)
    (h : TorIndependent U.2 V.2 W.2 uw.hom vw.hom) :
    TorIndependent X.2 Y.2 Bs.2 fX.hom gY.hom := by
  intro x y hxy
  obtain ⟨w₀, hw₀⟩ := hcSurj (geometricPointMap fX.hom x).image
  obtain ⟨wbar, -, hwbar⟩ := exists_geometricPoint_lift_of_isEtale B S hS W.2 Bs.2 c.hom
    hcEtale (geometricPointMap fX.hom x) w₀ hw₀
  have hcw : geometricPointMap c.hom wbar = geometricPointMap fX.hom x := Subtype.ext hwbar
  subst hu'X hu'W hv'Y hv'W
  obtain ⟨ubar, hax, huw⟩ :=
    exists_geometricPoint_of_isEtale_surjective B S hS sqX u' huEtale huSurj x wbar hcw.symm
  obtain ⟨vbar, hby, hvw⟩ :=
    exists_geometricPoint_of_isEtale_surjective B S hS sqY v' hvEtale hvSurj y wbar
      (hcw.trans hxy).symm
  subst hax hby huw
  obtain ⟨phiU, psiV, hphiU, hpsiV, hTor⟩ := h ubar vbar hvw.symm
  have hmUW := eq_etaleLocalRingMap U.2 (u' ≫ pW).hom ubar hphiU
  have hmVW := eq_etaleLocalRingMap V.2 (v' ≫ qW).hom vbar hpsiV
  subst hmUW hmVW
  refine ⟨etaleLocalRingMap X.2 fX.hom _, etaleLocalRingMap Y.2 gY.hom _,
    etaleLocalRingMap_isEtaleLocalRingMap X.2 fX.hom _,
    etaleLocalRingMap_isEtaleLocalRingMap Y.2 gY.hom _, torIndependent_of_ringEquiv _ _ _ _
    (etaleLocalRingIsoOfIsEtale B S hS c hcEtale (geometricPointMap (u' ≫ pW).hom ubar) ≪≫
      eqToIso (congrArg (etaleLocalRing B S hS Bs.1) hcw)).commRingCatIsoToRingEquiv
    (etaleLocalRingIsoOfIsEtale B S hS _ haEtale ubar).commRingCatIsoToRingEquiv
    (etaleLocalRingIsoOfIsEtale B S hS _ hbEtale vbar).commRingCatIsoToRingEquiv
    (fun r ↦ etaleLocalRingIsoOfIsEtale_hom_etaleLocalRingMap B S hS (u' ≫ pW) c (u' ≫ pX) fX
      (by simp [sqX.w]) hcEtale haEtale ubar hcw r)
    (fun r ↦ (etaleLocalRingIsoOfIsEtale_hom_etaleLocalRingMap_eqToHom B S hS (v' ≫ qW) c
      (v' ≫ qY) gY (by simp [sqY.w]) hcEtale hbEtale vbar _ hvw.symm (hcw.trans hxy) r).trans
        (congrArg _ (eqToHom_hom_eqToHom_trans (congrArg (etaleLocalRing B S hS Bs.1) hcw)
          (congrArg (etaleLocalRing B S hS Bs.1) hxy) _ _).symm)) hTor⟩

end AlgebraicGeometry.Space

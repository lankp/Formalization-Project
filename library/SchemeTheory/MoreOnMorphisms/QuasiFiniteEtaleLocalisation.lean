/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/QuasiFiniteEtaleLocalisation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.Tactic.ENatToNat
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField

/-!
# Étale localisation of quasi-finite morphisms

## Main results

* `AlgebraicGeometry.exists_etale_finite_opens_of_isolated_fiber_points`: after an étale base
  change, finitely many isolated points of a fibre have finite open neighbourhoods with one point
  over the distinguished point of the base, and purely inseparable extensions of the residue fields.

## References

* [Stacks Project, Tag 02LM](02LM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u v

namespace AlgebraicGeometry

/-- A point that is isolated in its fibre has a finite extension of residue fields. -/
private lemma finite_residueField_of_isIsolatedPoint {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) (hx : IsIsolatedPoint (f.asFiber x)) :
    let := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (S.residueField (f x)) (X.residueField x) := by
  have hprop : IsClosed ({f.asFiber x} : Set (f.fiber (f x))) ∧
      ¬ ∃ x' : f.fiber (f x), x' ≠ f.asFiber x ∧ x' ⤳ f.asFiber x :=
    ((quasiFiniteAt_tfae f x).out 2 3).mp hx
  exact (isClosed_asFiber_iff_finite_residueField f x).mp hprop.1

/-- Let `E i` be finitely many finite extensions of `κ(s)`.  Then there is an étale neighbourhood of
`s` whose residue field splits the minimal polynomials of the separable elements of the `E i`. -/
private lemma exists_etaleNeighborhood_residueField_splits
    {S : Scheme.{u}} (s : S) {n : ℕ} (E : Fin n → Type u)
    [∀ i, Field (E i)] [∀ i, Algebra (S.residueField s) (E i)]
    [∀ i, FiniteDimensional (S.residueField s) (E i)] :
    ∃ U : EtaleNeighborhood S s, ∀ (i : Fin n) (z : E i), IsSeparable (S.residueField s) z →
      ((minpoly (S.residueField s) z).map U.residueFieldMap.hom).Splits := by
  obtain ⟨L, _, _, _, _, hsplit⟩ :=
    DCAG.Etale.ResidueFieldRealization.exists_finite_isSeparable_splits
      (K := S.residueField s) (E := E)
  obtain ⟨U, hU⟩ := exists_etaleNeighborhood_residueField_algEquiv S s L
  let : Algebra (S.residueField s) (U.scheme.residueField U.point) :=
    U.residueFieldMap.hom.toAlgebra
  exact ⟨U, fun i z hz ↦ (hsplit i z hz).of_algHom hU.some.symm⟩

/-- Let `L` split the minimal polynomials of the separable elements of `E` over `K`.  Then a field
that is a quotient of `L ⊗[K] E` is purely inseparable over `L`. -/
private lemma isPurelyInseparable_comp_algebraMap_of_splits
    {K E L M : Type u} [Field K] [Field E] [Field L] [Field M]
    [Algebra K E] [Algebra K L] [FiniteDimensional K E]
    (hsplit : ∀ z : E, IsSeparable K z →
      ((minpoly K z).map (algebraMap K L)).Splits)
    (θ : L ⊗[K] E →+* M) (hθ : Function.Surjective θ) :
    (θ.comp (algebraMap L (L ⊗[K] E))).IsPurelyInseparable := by
  let : Algebra L M := (θ.comp (algebraMap L (L ⊗[K] E))).toAlgebra
  let ψ : E →+* M := θ.comp (Algebra.TensorProduct.includeRight : E →ₐ[K] L ⊗[K] E).toRingHom
  have hψ : (algebraMap L M).comp (algebraMap K L) = ψ.comp (algebraMap K E) := RingHom.ext fun a ↦
    congrArg θ (((Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] E).commutes a).trans
      ((Algebra.TensorProduct.includeRight : E →ₐ[K] L ⊗[K] E).commutes a).symm)
  have : ExpChar L (ringExpChar K) := expChar_of_injective_ringHom (algebraMap K L).injective _
  have key (t : L ⊗[K] E) : θ t ∈ perfectClosure L M := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      have hab : θ (a ⊗ₜ[K] b) = algebraMap L M a * ψ b :=
        (congrArg θ (by simp : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : E)) * ((1 : L) ⊗ₜ[K] b))).trans
          (map_mul θ _ _)
      rw [hab]
      exact mul_mem ((perfectClosure L M).algebraMap_mem a)
        ((mem_perfectClosure_iff_pow_mem (ringExpChar K)).mpr
          (DCAG.Etale.ResidueFieldRealization.exists_pow_mem_range_of_splits _ ψ (algebraMap L M)
            hψ hsplit b))
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  exact isPurelyInseparable_iff_perfectClosure_eq_top.mpr
    (top_le_iff.mp fun z _ ↦ (hθ z).elim fun t ht ↦ ht ▸ key t)

/-- Let the first projection of a point `y` of `X ×_S Y` be isolated in its fibre over `S`.  Then
`y` is isolated in its fibre over `Y`. -/
private lemma isIsolatedPoint_asFiber_pullback_snd
    {X S Y : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (g : Y ⟶ S) (y : ↑(pullback f g))
    (hx : IsIsolatedPoint (f.asFiber (pullback.fst f g y))) :
    IsIsolatedPoint ((pullback.snd f g).asFiber y) := by
  let W := f.quasiFiniteLocus
  have hW : pullback.fst f g y ∈ W :=
    f.mem_quasiFiniteLocus.mpr (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr hx)
  let e := pullback.map (W.ι ≫ f) g f g W.ι (𝟙 Y) (𝟙 S) (by simp) (by simp)
  have hy : y ∈ Set.range e := by
    rw [Scheme.Pullback.range_map]
    exact ⟨⟨⟨_, hW⟩, rfl⟩, ⟨pullback.snd f g y, by simp⟩⟩
  obtain ⟨z, rfl⟩ := hy
  have he : e ≫ pullback.snd f g = pullback.snd (W.ι ≫ f) g := by simp [e]
  have hq : (e ≫ pullback.snd f g).QuasiFiniteAt z :=
    he ▸ (pullback.snd (W.ι ≫ f) g).quasiFiniteAt z
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp
    (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.mp hq)

/-- Let `B` be finite over `R`.  Then a pushout of `A` and `B` over `R` is finite over `A`. -/
private lemma moduleFinite_of_isPushout_tensorProduct {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Module.Finite R B]
    {P : CommRingCat.{u}}
    {inl : CommRingCat.of A ⟶ P} {inr : CommRingCat.of B ⟶ P}
    (h : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R B)) inl inr) :
    let := inl.hom.toAlgebra
    Module.Finite A P := by
  let : Algebra A P := inl.hom.toAlgebra
  let ep : P ≅ CommRingCat.of (A ⊗[R] B) :=
    h.isoIsPushout (CommRingCat.of A) (CommRingCat.of B)
      (CommRingCat.isPushout_tensorProduct R A B)
  let e : CommRingCat.of (A ⊗[R] B) ≅ P := ep.symm
  let er : (A ⊗[R] B) ≃+* P := e.commRingCatIsoToRingEquiv
  have he : (algebraMap A P).comp (RingEquiv.refl A) =
      er.toRingHom.comp (algebraMap A (A ⊗[R] B)) := by
    ext a
    have hh := congrArg (fun k ↦ k.hom a)
      (IsPushout.inl_isoIsPushout_hom (CommRingCat.of A) (CommRingCat.of B)
        (CommRingCat.isPushout_tensorProduct R A B) h)
    convert hh.symm using 1 <;> rfl
  have : Module.Finite A (A ⊗[R] B) := Module.Finite.base_change R A B
  exact Module.Finite.of_equiv_equiv (RingEquiv.refl A) er he

/-- Let `L` split the minimal polynomials of the separable elements of `E` over `K`.  Then the
residue fields of a pushout of `L` and `E` over `K` are purely inseparable over `L`. -/
private lemma isPurelyInseparable_residueField_of_isPushout_of_splits
    {K E L : Type u} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] [FiniteDimensional K E]
    {P : CommRingCat.{u}} {inl : CommRingCat.of L ⟶ P}
    {inr : CommRingCat.of E ⟶ P}
    (h : IsPushout (CommRingCat.ofHom (algebraMap K L))
      (CommRingCat.ofHom (algebraMap K E)) inl inr)
    (hsplit : ∀ z : E, IsSeparable K z →
      ((minpoly K z).map (algebraMap K L)).Splits)
    (p : PrimeSpectrum P) :
    (inl ≫ CommRingCat.ofHom (algebraMap P p.asIdeal.ResidueField)).hom.IsPurelyInseparable := by
  let := inl.hom.toAlgebra
  have : Module.Finite L P := moduleFinite_of_isPushout_tensorProduct h
  have : IsArtinianRing P := IsArtinianRing.of_finite L P
  have : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
  let e := (CommRingCat.isPushout_tensorProduct K L E).isoIsPushout
    (CommRingCat.of L) (CommRingCat.of E) h
  let θ := (algebraMap P p.asIdeal.ResidueField).comp e.hom.hom
  have hθ : Function.Surjective θ :=
    p.asIdeal.algebraMap_residueField_surjective.comp
      e.commRingCatIsoToRingEquiv.surjective
  have hinc : (CommRingCat.ofHom (algebraMap L (L ⊗[K] E))) ≫ e.hom = inl :=
    IsPushout.inl_isoIsPushout_hom _ _ _ _
  have hp := isPurelyInseparable_comp_algebraMap_of_splits hsplit θ hθ
  change ((CommRingCat.ofHom (algebraMap L (L ⊗[K] E))) ≫ e.hom ≫
    CommRingCat.ofHom (algebraMap P p.asIdeal.ResidueField)).hom.IsPurelyInseparable at hp
  simpa only [← Category.assoc, hinc] using hp

/-- If `g ∘ f` is purely inseparable, so is `f`. -/
private lemma isPurelyInseparable_of_comp {K L M : Type*} [Field K] [Field L] [Field M]
    (f : K →+* L) (g : L →+* M) (h : (g.comp f).IsPurelyInseparable) :
    f.IsPurelyInseparable := by
  algebraize [f, g, g.comp f]
  exact IsPurelyInseparable.tower_bot K L M

/-- If `g ∘ f` is purely inseparable, so is `g`. -/
private lemma isPurelyInseparable_of_comp_top {K L M : Type*} [Field K] [Field L] [Field M]
    (f : K →+* L) (g : L →+* M) (h : (g.comp f).IsPurelyInseparable) :
    g.IsPurelyInseparable := by
  algebraize [f, g, g.comp f]
  exact IsPurelyInseparable.tower_top K L M

/-- The ideal of a point of `Spec R` is prime. -/
private instance spec_asIdeal_isPrime (R : CommRingCat.{u}) (p : Spec R) :
    p.asIdeal.IsPrime := p.isPrime

/-- For a point `p` of `Spec (κ(x) ⊗ κ(y))`, the map `κ(y) ⟶ κ(p)` is that on residue fields of the
second projection of `X ×_S Y`, followed by that of `Spec (κ(x) ⊗ κ(y)) ⟶ X ×_S Y`. -/
private lemma tensorInr_comp_algebraMap_residueField {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (T : Scheme.Pullback.Triplet f g) (p : Spec T.tensor) :
    (Y.residueFieldCongr (T.snd_SpecTensorTo_apply p)).inv ≫
      (pullback.snd f g).residueFieldMap (T.SpecTensorTo p) ≫
      T.SpecTensorTo.residueFieldMap p ≫ (Scheme.Spec.residueFieldIso T.tensor p).hom =
        T.tensorInr ≫ CommRingCat.ofHom (algebraMap T.tensor p.asIdeal.ResidueField) := by
  apply Spec.map_injective
  rw [← cancel_mono (Y.fromSpecResidueField T.y)]
  simp only [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_inv,
    Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  simp only [Category.assoc, T.specTensorTo_snd, ← Spec.map_comp_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

/-- If `κ(x)` is finite over `κ(s)`, then `Spec (κ(x) ⊗ κ(y))` is finite. -/
private lemma finite_spec_tensor {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (T : Scheme.Pullback.Triplet f g)
    (hT : ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom.Finite) :
    Finite (Spec T.tensor) := by
  let : Algebra (S.residueField T.s) (X.residueField T.x) :=
    ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom.toAlgebra
  let : Algebra (S.residueField T.s) (Y.residueField T.y) :=
    ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.toAlgebra
  have : Module.Finite (S.residueField T.s) (X.residueField T.x) := hT
  let : Algebra (Y.residueField T.y) T.tensor := T.tensorInr.hom.toAlgebra
  have : Module.Finite (Y.residueField T.y) T.tensor :=
    moduleFinite_of_isPushout_tensorProduct (R := S.residueField T.s) (B := X.residueField T.x)
      (IsPushout.of_hasPushout _ _).flip
  have : IsArtinianRing T.tensor := .of_finite (Y.residueField T.y) _
  exact inferInstanceAs (Finite (PrimeSpectrum T.tensor))

/-- Let `κ(x)` be finite over `κ(s)`, and let `κ(y)` split the minimal polynomials of its separable
elements.  Then at the points of `X ×_S Y` over `x` and `y`, the second projection has purely
inseparable residue field extensions. -/
private lemma isPurelyInseparable_residueFieldMap_snd {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (T : Scheme.Pullback.Triplet f g)
    (hT : ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom.Finite)
    (hsplit : letI := ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom.toAlgebra
      ∀ z : X.residueField T.x, IsSeparable (S.residueField T.s) z →
        ((minpoly (S.residueField T.s) z).map
          ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom).Splits)
    (p : Spec T.tensor) :
    ((pullback.snd f g).residueFieldMap (T.SpecTensorTo p)).hom.IsPurelyInseparable := by
  let : Algebra (S.residueField T.s) (X.residueField T.x) :=
    ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom.toAlgebra
  let : Algebra (S.residueField T.s) (Y.residueField T.y) :=
    ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.toAlgebra
  have : FiniteDimensional (S.residueField T.s) (X.residueField T.x) := hT
  have hp := isPurelyInseparable_residueField_of_isPushout_of_splits (K := S.residueField T.s)
    (E := X.residueField T.x) (L := Y.residueField T.y) (inl := T.tensorInr) (inr := T.tensorInl)
    (IsPushout.of_hasPushout _ _).flip hsplit p
  have h := congrArg CommRingCat.Hom.hom (tensorInr_comp_algebraMap_residueField T p)
  exact isPurelyInseparable_of_comp _ _ (isPurelyInseparable_of_comp_top _ _ (h.symm ▸ hp))

/-- Let the points `x i` over `s` be isolated in their fibre.  Then there is an étale neighbourhood
`(U, u)` of `s` such that over each `x i` and `u` there are finitely many points of `X ×_S U`, with
residue fields purely inseparable over `κ(u)`. -/
private lemma exists_etaleNeighborhood_isPurelyInseparable
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] {n : ℕ} (s : S) (x : Fin n → X)
    (hx : ∀ i, f (x i) = s) (hx_isolated : ∀ i, IsIsolatedPoint (f.asFiber (x i))) :
    ∃ U : EtaleNeighborhood S s, ∀ i,
      {y | pullback.snd f U.toBase y = U.point ∧ pullback.fst f U.toBase y = x i}.Finite ∧
        ∀ y, pullback.snd f U.toBase y = U.point ∧ pullback.fst f U.toBase y = x i →
          ((pullback.snd f U.toBase).residueFieldMap y).hom.IsPurelyInseparable := by
  let (i : Fin n) : Algebra (S.residueField s) (X.residueField (x i)) :=
    ((S.residueFieldCongr (hx i)).inv ≫ f.residueFieldMap (x i)).hom.toAlgebra
  have hfin (i) : ((S.residueFieldCongr (hx i)).inv ≫ f.residueFieldMap (x i)).hom.Finite :=
    RingHom.Finite.comp (finite_residueField_of_isIsolatedPoint f (x i) (hx_isolated i))
      (RingHom.Finite.of_surjective _
        (S.residueFieldCongr (hx i)).symm.commRingCatIsoToRingEquiv.surjective)
  have (i : Fin n) : FiniteDimensional (S.residueField s) (X.residueField (x i)) := hfin i
  obtain ⟨U, hU⟩ := exists_etaleNeighborhood_residueField_splits s fun i ↦ X.residueField (x i)
  refine ⟨U, fun i ↦ ?_⟩
  let T : Scheme.Pullback.Triplet f U.toBase :=
    { x := x i, y := U.point, s := s, hx := hx i, hy := U.map_point }
  have hT (y) (hy : pullback.snd f U.toBase y = U.point ∧ pullback.fst f U.toBase y = x i) :
      y ∈ Set.range T.SpecTensorTo := by
    have h : Scheme.Pullback.Triplet.ofPoint y = T := Scheme.Pullback.Triplet.ext hy.2 hy.1
    exact h ▸ ⟨_, Scheme.Pullback.SpecTensorTo_SpecOfPoint y⟩
  have := finite_spec_tensor T (hfin i)
  refine ⟨(Set.finite_range T.SpecTensorTo).subset hT, fun y hy ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hT y hy
  exact isPurelyInseparable_residueFieldMap_snd T (hfin i) (hU i) p

/-- If `g : U ⟶ S` induces an isomorphism on the residue fields at `u`, then the first projection of
`X ×_S U` is injective on the fibre over `u`. -/
private lemma injOn_pullback_fst_fiber_of_isIso_residueFieldMap {X S U : Scheme.{u}} (f : X ⟶ S)
    (g : U ⟶ S) (u : U) [IsIso (g.residueFieldMap u)] :
    Set.InjOn (pullback.fst f g) ((pullback.snd f g) ⁻¹' {u}) := by
  have hfac := baseChangeFiberMap_comp_fiberι f g u
  intro a ha b hb hab
  obtain ⟨a, rfl⟩ := ((pullback.snd f g).range_fiberι u).ge ha
  obtain ⟨b, rfl⟩ := ((pullback.snd f g).range_fiberι u).ge hb
  have : baseChangeFiberMap f g u a = baseChangeFiberMap f g u b :=
    (f.fiberι (g u)).isEmbedding.injective
      ((congrArg (fun h : (pullback.snd f g).fiber u ⟶ X ↦ h a) hfac).trans
        (hab.trans (congrArg (fun h : (pullback.snd f g).fiber u ⟶ X ↦ h b) hfac).symm))
  exact congrArg _ ((baseChangeFiberMap f g u).isEmbedding.injective this)

/-- Let `h` be finite, let `z` be the only point over `w`, and let the residue field of `z` be
purely inseparable.  Then `κ(z)` is finite and purely inseparable over `κ(w)`. -/
private lemma finite_and_isPurelyInseparable_residueFieldMap {Z W : Scheme.{u}} (h : Z ⟶ W)
    [IsFinite h] {z : Z} {w : W} (hz : h ⁻¹' {w} = {z})
    (hpure : (h.residueFieldMap z).hom.IsPurelyInseparable) :
    ∃ hw : h z = w,
      RingHom.Finite (((W.residueFieldCongr hw).inv ≫ h.residueFieldMap z).hom) ∧
      ((W.residueFieldCongr hw).inv ≫ h.residueFieldMap z).hom.IsPurelyInseparable := by
  have hw : h z = w := hz.ge rfl
  subst hw
  refine ⟨rfl, ?_⟩
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.id_comp]
  exact ⟨finite_residueField_of_isIsolatedPoint h z
    (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp (h.quasiFiniteAt z)), hpure⟩

/-- Let `t ≫ q = h ≫ r`, let `t` induce an isomorphism on the residue fields at `z`, and let the
extension of `q` at `t z` be purely inseparable.  Then so is that of `h` at `z`. -/
private lemma isPurelyInseparable_residueFieldMap_of_comp_eq {Z P U W : Scheme.{u}} (t : Z ⟶ P)
    (q : P ⟶ U) (h : Z ⟶ W) (r : W ⟶ U) (w : t ≫ q = h ≫ r) (z : Z) [IsIso (t.residueFieldMap z)]
    (hq : (q.residueFieldMap (t z)).hom.IsPurelyInseparable) :
    (h.residueFieldMap z).hom.IsPurelyInseparable := by
  have hc : ((t ≫ q).residueFieldMap z).hom.IsPurelyInseparable := by
    rw [Scheme.residueFieldMap_comp]
    exact hq.comp (RingHom.isPurelyInseparable_of_surjective _
      (asIso (t.residueFieldMap z)).commRingCatIsoToRingEquiv.surjective)
  rw [w, Scheme.residueFieldMap_comp] at hc
  exact isPurelyInseparable_of_comp_top _ _ hc

/-- Let `V'` be an open of `(X ×_S U) ×_U U'` that is finite over `U'`, with one point `v'` over
`u'`, and let the first projection induce an isomorphism on the residue fields at `v'`.  Then the
corresponding open of `X ×_S U'` has the same properties, and purely inseparable residue field at
`v'` if `X ×_S U ⟶ U` has at the image of `v'`. -/
private lemma exists_opens_pullback_comp {X S U U' : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ S)
    (r : U' ⟶ U) {u' : U'} {V' : (pullback (pullback.snd f g) r).Opens} {v' : V'}
    (hfin : IsFinite (V'.ι ≫ pullback.snd (pullback.snd f g) r))
    (hv' : (V'.ι ≫ pullback.snd (pullback.snd f g) r) ⁻¹' {u'} = {v'})
    (hres : IsIso ((V'.ι ≫ pullback.fst (pullback.snd f g) r).residueFieldMap v'))
    (hpure : ((pullback.snd f g).residueFieldMap
      ((V'.ι ≫ pullback.fst (pullback.snd f g) r) v')).hom.IsPurelyInseparable) :
    ∃ (V : (pullback f (r ≫ g)).Opens) (v : V),
      V.ι v = (pullbackLeftPullbackSndIso f g r).hom (V'.ι v') ∧
      IsFinite (V.ι ≫ pullback.snd f (r ≫ g)) ∧
      (V.ι ≫ pullback.snd f (r ≫ g)) ⁻¹' {u'} = {v} ∧
      ((V.ι ≫ pullback.snd f (r ≫ g)).residueFieldMap v).hom.IsPurelyInseparable := by
  let j := V'.ι ≫ (pullbackLeftPullbackSndIso f g r).hom
  let i := j.isoOpensRange
  have hi : j.opensRange.ι = i.inv ≫ j :=
    (Iso.eq_inv_comp i).mpr (Scheme.Hom.isoOpensRange_hom_ι j)
  have hs : j.opensRange.ι ≫ pullback.snd f (r ≫ g) =
      i.inv ≫ V'.ι ≫ pullback.snd (pullback.snd f g) r := by simp [hi, j]
  obtain ⟨v, rfl⟩ : ∃ v, i.inv v = v' := ⟨i.hom v',
    congrArg (fun k : V'.toScheme ⟶ V'.toScheme ↦ k v') i.hom_inv_id⟩
  refine ⟨j.opensRange, v, congrArg (fun h : j.opensRange.toScheme ⟶ _ ↦ h v) hi, ?_, ?_, ?_⟩
  · rw [hs]
    infer_instance
  · rw [hs]
    exact Set.ext fun z ↦
      (Set.ext_iff.mp hv' (i.inv z)).trans i.inv.isEmbedding.injective.eq_iff
  · have : IsIso ((i.inv ≫ V'.ι ≫ pullback.fst (pullback.snd f g) r).residueFieldMap v) := by
      rw [Scheme.residueFieldMap_comp i.inv]
      exact IsIso.comp_isIso' hres inferInstance
    exact isPurelyInseparable_residueFieldMap_of_comp_eq
      (i.inv ≫ V'.ι ≫ pullback.fst (pullback.snd f g) r) (pullback.snd f g) _ r
      (by rw [hs]; simp [pullback.condition]) v hpure

/-- Let the points `y k` of `X ×_S U` over the distinguished point of an étale neighbourhood `U` of
`s` be isolated in their fibre, with purely inseparable residue fields.  Then there are an étale
neighbourhood `W` of `s`, a morphism `π : X ×_S W ⟶ X ×_S U` over `X`, injective on the
distinguished fibre, and for each `k` an open `V k` of `X ×_S W`, finite over `W`, with one point
over the distinguished point; the image of this point is `y k`. -/
private lemma exists_opens_of_isIsolatedPoint {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    {s : S} (U : EtaleNeighborhood S s) {ι : Type*} [Finite ι] (y : ι → ↥(pullback f U.toBase))
    (hy : ∀ k, pullback.snd f U.toBase (y k) = U.point)
    (hiso : ∀ k, IsIsolatedPoint ((pullback.snd f U.toBase).asFiber (y k)))
    (hpure : ∀ k, ((pullback.snd f U.toBase).residueFieldMap (y k)).hom.IsPurelyInseparable) :
    ∃ (W : EtaleNeighborhood S s) (π : pullback f W.toBase ⟶ pullback f U.toBase)
      (V : ι → (pullback f W.toBase).Opens) (v : ∀ k, V k),
      π ≫ pullback.fst f U.toBase = pullback.fst f W.toBase ∧
      (∀ z, pullback.snd f W.toBase z = W.point → pullback.snd f U.toBase (π z) = U.point) ∧
      Set.InjOn π (pullback.snd f W.toBase ⁻¹' {W.point}) ∧
      ∀ k, π ((V k).ι (v k)) = y k ∧ IsFinite ((V k).ι ≫ pullback.snd f W.toBase) ∧
        ((V k).ι ≫ pullback.snd f W.toBase) ⁻¹' {W.point} = {v k} ∧
        (((V k).ι ≫ pullback.snd f W.toBase).residueFieldMap (v k)).hom.IsPurelyInseparable := by
  obtain ⟨n, ⟨c⟩⟩ := Finite.exists_equiv_fin ι
  let q := pullback.snd f U.toBase
  obtain ⟨U', hU', V', v', hfin, hsingle, hfst, hres⟩ :=
    exists_elementaryEtaleNeighborhood_finite_opens_of_isolated_fiber_points q U.point n
      (y ∘ c.symm) (fun _ ↦ hy _) fun _ ↦ hiso _
  have : IsIso (U'.toBase.residueFieldMap U'.point) := U'.isElementary_iff.mp hU'
  let a := pullbackLeftPullbackSndIso f U.toBase U'.toBase
  have H (k : ι) := exists_opens_pullback_comp f U.toBase U'.toBase (hfin (c k)) (hsingle (c k))
    (hres (c k)) (by rw [hfst]; exact hpure _)
  choose V v hv hV using H
  have ha (z) (hz : pullback.snd f (U'.toBase ≫ U.toBase) z = U'.point) :
      pullback.snd q U'.toBase (a.inv z) = U'.point :=
    (congrArg (fun h : pullback f (U'.toBase ≫ U.toBase) ⟶ _ ↦ h z)
      (pullbackLeftPullbackSndIso_inv_snd_snd f U.toBase U'.toBase)).trans hz
  refine ⟨U.comp U', a.inv ≫ pullback.fst q U'.toBase, V, v, ?_, fun z hz ↦ ?_, ?_,
    fun k ↦ ⟨?_, hV k⟩⟩
  · exact (Category.assoc _ _ _).trans (pullbackLeftPullbackSndIso_inv_fst f U.toBase U'.toBase)
  · exact (congrArg (fun h : pullback q U'.toBase ⟶ _ ↦ h (a.inv z)) pullback.condition).trans
      ((congrArg U'.toBase (ha z hz)).trans U'.map_point)
  · exact (injOn_pullback_fst_fiber_of_isIso_residueFieldMap q U'.toBase U'.point).comp
      a.inv.isEmbedding.injective.injOn ha
  · have h : a.inv ((V k).ι (v k)) = (V' (c k)).ι (v' (c k)) :=
      (congrArg a.inv (hv k)).trans (by simp [a])
    exact (congrArg (pullback.fst q U'.toBase) h).trans
      ((hfst (c k)).trans (congrArg y (c.symm_apply_apply k)))

/-- Let `x i` be finitely many distinct points over `s`, isolated in their fibre.  Then there are an
étale neighbourhood `(U, u)` of `s` and opens `V i j` of `X ×_S U`, finite over `U`, with one point
`v i j` over `u`.  The `v i j` are the points of `X ×_S U` over `x i` and `u`, each once, and their
residue fields are finite and purely inseparable over `κ(u)`.  See also [EGA IV, 18.12.1]. -/
@[stacks 02LM]
theorem exists_etale_finite_opens_of_isolated_fiber_points
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (n : ℕ) (s : S) (x : Fin n → X) (hx : ∀ i, f (x i) = s)
    (hx_injective : Function.Injective x)
    (hx_isolated : ∀ i, IsIsolatedPoint (f.asFiber (x i))) :
    ∃ (U : EtaleNeighborhood S s)
      (m : Fin n → ℕ)
      (V : ∀ i, Fin (m i) → (pullback f U.toBase).Opens)
      (v : ∀ i j, V i j),
      (∀ i j,
        let g := (V i j).ι ≫ pullback.snd f U.toBase
        IsFinite g ∧
          g ⁻¹' {U.point} = {v i j} ∧
          ((V i j).ι ≫ pullback.fst f U.toBase) (v i j) = x i ∧
          ∃ hvu : g (v i j) = U.point,
            RingHom.Finite (((U.scheme.residueFieldCongr hvu).inv ≫
              g.residueFieldMap (v i j)).hom) ∧
            ((U.scheme.residueFieldCongr hvu).inv ≫
              g.residueFieldMap (v i j)).hom.IsPurelyInseparable) ∧
      Function.Injective (fun p : Σ i, Fin (m i) ↦ (V p.1 p.2).ι (v p.1 p.2)) ∧
      (∀ i (y : ↥(pullback f U.toBase)),
        (pullback.snd f U.toBase) y = U.point →
        (pullback.fst f U.toBase) y = x i →
        ∃ j, (V i j).ι (v i j) = y) := by
  obtain ⟨U, hU⟩ := exists_etaleNeighborhood_isPurelyInseparable f s x hx hx_isolated
  choose m y hy hyF using fun i ↦ (hU i).1.fin_param
  have hmem (i j) :
      pullback.snd f U.toBase (y i j) = U.point ∧ pullback.fst f U.toBase (y i j) = x i :=
    (hyF i).le ⟨j, rfl⟩
  obtain ⟨W, π, V, v, hπ, hπ', hinj, hV⟩ := exists_opens_of_isIsolatedPoint f U
    (fun p : Σ i, Fin (m i) ↦ y p.1 p.2) (fun p ↦ (hmem p.1 p.2).1)
    (fun p ↦ isIsolatedPoint_asFiber_pullback_snd f U.toBase _
      (by rw [(hmem p.1 p.2).2]; exact hx_isolated _))
    fun p ↦ (hU p.1).2 _ (hmem p.1 p.2)
  have hfst (z) : pullback.fst f W.toBase z = pullback.fst f U.toBase (π z) :=
    (congrArg (fun h : pullback f W.toBase ⟶ X ↦ h z) hπ).symm
  refine ⟨W, m, fun i j ↦ V ⟨i, j⟩, fun i j ↦ v ⟨i, j⟩, fun i j ↦ ?_, ?_, fun i z hz hzx ↦ ?_⟩
  · obtain ⟨hv, hfin, hsingle, hpure⟩ := hV ⟨i, j⟩
    exact ⟨hfin, hsingle, (hfst _).trans ((congrArg _ hv).trans (hmem i j).2),
      finite_and_isPurelyInseparable_residueFieldMap _ hsingle hpure⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h' : y i j = y i' j' := (hV ⟨i, j⟩).1.symm.trans ((congrArg π h).trans (hV ⟨i', j'⟩).1)
    obtain rfl : i = i' :=
      hx_injective ((hmem i j).2.symm.trans ((congrArg _ h').trans (hmem i' j').2))
    obtain rfl := hy i h'
    rfl
  · obtain ⟨j, hj⟩ := (hyF i).ge (show π z ∈ _ from ⟨hπ' z hz, (hfst z).symm.trans hzx⟩)
    exact ⟨j, hinj ((hV ⟨i, j⟩).2.2.1.ge rfl) hz ((hV ⟨i, j⟩).1.trans hj)⟩

end AlgebraicGeometry

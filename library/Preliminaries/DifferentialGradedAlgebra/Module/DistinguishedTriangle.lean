/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DistinguishedTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the triangles are images of
triangles of differential graded modules; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public import Preliminaries.DifferentialGradedAlgebra.Cone
public import Preliminaries.DifferentialGradedAlgebra.HomotopyCategoryShift
public import Preliminaries.DifferentialGradedAlgebra.Module.ConnectingHom
public import Preliminaries.Tags.StacksAttribute

/-!
# Distinguished triangles of differential graded modules

An admissible short exact sequence `0 → K → L → M → 0` gives a triangle `K → L → M → K[1]` in the
homotopy category, whose third arrow is the connecting homomorphism. A triangle is distinguished if
it is isomorphic to one of these. The distinguished triangles are also those isomorphic to a
triangle `K → L → C(f) → K[1]` of a cone, with the negative of the projection as third arrow.

## Main definitions

* `DifferentialGradedModule.associatedTriangle`: the triangle of an admissible short exact sequence
* `DifferentialGradedModule.IsDistinguishedTriangle`: distinguished triangles
* `DifferentialGradedModule.coneTriangle`: the triangle of the cone of a homomorphism

## Main results

* `DifferentialGradedModule.associatedTriangleOfSplittings_eq`: the triangle does not depend on the
  splittings
* `DifferentialGradedModule.isDistinguishedTriangle_iff_coneTriangle`: distinguished triangles are
  those of cones

## References

* [Stacks Project, Tag 09K8](https://stacks.math.columbia.edu/tag/09K8)
* [Stacks Project, Tag 09KB](https://stacks.math.columbia.edu/tag/09KB)
* [Stacks Project, Tag 09KF](https://stacks.math.columbia.edu/tag/09KF)
-/

@[expose] public section

open CategoryTheory Pretriangulated

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
  {K L M : DifferentialGradedModule.{u, v, w} A}

/-- A homomorphism with a section `s` such that `p ≫ s` is homotopic to the identity is an
isomorphism in the homotopy category. -/
@[simps]
def isoOfSection (p : K ⟶ L) (s : L ⟶ K) (hs : s ≫ p = 𝟙 L) (h : Homotopy (𝟙 K) (p ≫ s)) :
    (toHomotopyCategory.{u, v, w} A).obj K ≅ (toHomotopyCategory.{u, v, w} A).obj L where
  hom := (toHomotopyCategory.{u, v, w} A).map p
  inv := (toHomotopyCategory.{u, v, w} A).map s
  hom_inv_id := by
    rw [← Functor.map_comp, ← toHomotopyCategory_map_eq h, CategoryTheory.Functor.map_id]
  inv_hom_id := by rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]

section Associated

variable {f : K ⟶ L} {g : L ⟶ M}

/-- The triangle `K → L → M → K[1]` of compatible splittings in the homotopy category. -/
noncomputable def associatedTriangleOfSplittings (c : CompatibleSplittings f g) :
    Triangle (HomotopyCategory.{u, v, w} A) :=
  (toHomotopyCategory.{u, v, w} A).mapTriangle.obj (.mk f g (connectingHom c))

/-- The triangle `K → L → M → K[1]` of an admissible short exact sequence in the homotopy category.
-/
@[stacks 09K8 "part (1)"]
noncomputable def associatedTriangle (f : K ⟶ L) (g : L ⟶ M) (hfg : IsAdmissibleShortExact f g) :
    Triangle (HomotopyCategory.{u, v, w} A) :=
  associatedTriangleOfSplittings (nonempty_compatibleSplittings hfg).some

/-- A triangle of the homotopy category is distinguished when it is isomorphic to the triangle of an
admissible short exact sequence. -/
@[stacks 09K8 "part (2)"]
def IsDistinguishedTriangle (T : Triangle (HomotopyCategory.{u, v, w} A)) : Prop :=
  ∃ (K L M : DifferentialGradedModule.{u, v, w} A) (f : K ⟶ L) (g : L ⟶ M)
    (hfg : IsAdmissibleShortExact f g),
    Nonempty (T ≅ associatedTriangle f g hfg)

/-- A triangle that is isomorphic to a distinguished triangle is distinguished. -/
theorem isDistinguishedTriangle_of_iso {T T' : Triangle (HomotopyCategory.{u, v, w} A)} (e : T ≅ T')
    (hT : IsDistinguishedTriangle T) : IsDistinguishedTriangle T' :=
  let ⟨K, L, M, f, g, hfg, ⟨i⟩⟩ := hT
  ⟨K, L, M, f, g, hfg, ⟨e.symm ≪≫ i⟩⟩

end Associated

section Cone

/-- The triangle `K → L → C(f) → K[1]` of differential graded modules with the arrows `f`, the
inclusion in the cone, and the negative of the projection. -/
noncomputable def moduleConeTriangle (f : K ⟶ L) :
    Triangle (DifferentialGradedModule.{u, v, w} A) :=
  .mk f (coneInclusion f) (-coneProjection f)

/-- The cone triangle of `f` in the homotopy category. -/
noncomputable def coneTriangle (f : K ⟶ L) : Triangle (HomotopyCategory.{u, v, w} A) :=
  (toHomotopyCategory.{u, v, w} A).mapTriangle.obj (moduleConeTriangle f)

variable {f : K ⟶ L} {g : L ⟶ M} (c : CompatibleSplittings f g)

/-- The homomorphism `(l, k) ↦ g l` from the cone of `f` to `M`. -/
def coneToQuotient (h : ∀ x, g.toFun (f.toFun x) = 0) : coneModule f ⟶ M :=
  coneDesc f g
    { toLinearMap := 0
      map_grading := fun _ _ _ ↦ zero_mem _
      homotopy_eq := fun x ↦ by simpa using h x }

/-- The homomorphism `x ↦ (s x, -δ x)` from `M` to the cone of `f`. -/
noncomputable def quotientToCone : M ⟶ coneModule f where
  toFun := c.s.toFun.prod (-(connectingHom c).toFun)
  map_smul x a := Prod.ext (c.s.map_smul x a)
    ((congrArg Neg.neg ((connectingHom c).map_smul x a)).trans (smul_neg _ _).symm)
  map_grading n x hx := (mem_coneGrading n _).mpr
    ⟨c.s.map_grading n x hx, neg_mem ((connectingHom c).map_grading n x hx)⟩
  map_d := LinearMap.ext fun x ↦ by
    have hδ : (connectingHom c).toFun (M.d x) = (shift K 1).d ((connectingHom c).toFun x) :=
      Hom.toFun_d_apply _ x
    refine Prod.ext ((c.s_d x).trans ?_) ((congrArg Neg.neg hδ).trans ?_)
    · exact (sub_eq_add_neg _ _).trans (congrArg _ (map_neg f.toFun _).symm)
    · change -(shift K 1).d ((connectingHom c).toFun x) = -K.d (-(connectingHom c).toFun x)
      simp [shift_d, Units.smul_def]

/-- The homomorphism from `M` to the cone followed by the negative of the projection is the
connecting homomorphism. -/
theorem quotientToCone_comp : quotientToCone c ≫ (-coneProjection f) = connectingHom c :=
  Hom.ext (LinearMap.ext fun _ ↦ neg_neg _)

/-- The cone of `f` is isomorphic to `M` in the homotopy category. -/
noncomputable def coneIsoQuotient :
    (toHomotopyCategory.{u, v, w} A).obj (coneModule f) ≅ (toHomotopyCategory.{u, v, w} A).obj M :=
  isoOfSection (coneToQuotient c.g_f) (quotientToCone c)
    (Hom.ext (LinearMap.ext fun x ↦ (add_zero _).trans (c.g_s x)))
    { toLinearMap :=
        { toFun := fun x ↦ ((0 : L.M), c.π.toFun x.1)
          map_add' := fun x y ↦ Prod.ext (add_zero _).symm (map_add c.π.toFun x.1 y.1)
          map_smul' := fun a x ↦ Prod.ext (smul_zero _).symm (c.π.map_smul x.1 a.unop) }
      map_grading := fun n x hx ↦ (mem_coneGrading _ _).mpr ⟨zero_mem _, by
        rw [sub_add_cancel]
        exact c.π.map_grading n x.1 ((mem_coneGrading n x).mp hx).1⟩
      homotopy_eq := fun x ↦ by
        have h := c.decomposition x.1
        refine Prod.ext ?_ ?_
        · change x.1 - c.s.toFun (g.toFun x.1 + 0) = L.d 0 + f.toFun (c.π.toFun x.1) + 0
          rw [add_zero, add_zero, map_zero, zero_add, sub_eq_iff_eq_add, h]
        · change x.2 - -c.π.toFun (L.d (c.s.toFun (g.toFun x.1 + 0))) =
            -K.d (c.π.toFun x.1) + c.π.toFun (L.d x.1 + f.toFun x.2)
          rw [add_zero, map_add c.π.toFun (L.d x.1), c.π_f, c.π_d x.1]
          abel }

/-- The triangle of compatible splittings of `f` and `g` is isomorphic to the cone triangle of `f`.
-/
@[stacks 09KF "part (1)", sga "4 XVII 1.1.1" "DG modules over a DGA"]
noncomputable def coneTriangleIso : coneTriangle f ≅ associatedTriangleOfSplittings c :=
  let Q := toHomotopyCategory.{u, v, w} A
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (coneIsoQuotient c)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Q.map_comp _ _).symm.trans <| (congrArg Q.map (coneInclusion_coneDesc _ _ _)).trans
      (Category.id_comp _).symm) <| by
      refine ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _)).trans ?_
      change Q.map (-coneProjection f) ≫ (Q.commShiftIso (1 : ℤ)).hom.app K =
        (coneIsoQuotient c).hom ≫ Q.map (connectingHom c) ≫ (Q.commShiftIso (1 : ℤ)).hom.app K
      rw [← quotientToCone_comp c, Q.map_comp, Category.assoc]
      exact ((coneIsoQuotient c).hom_inv_id_assoc _).symm

/-- The class of the connecting homomorphism does not depend on the compatible splittings. -/
@[sga "4½ Etat_0 1.2.4" "partial"]
theorem toHomotopyCategory_map_connectingHom_eq (c c' : CompatibleSplittings f g) :
    (toHomotopyCategory.{u, v, w} A).map (connectingHom c) = (toHomotopyCategory.{u, v, w} A).map
      (connectingHom c') := by
  have h (c : CompatibleSplittings f g) :
      (toHomotopyCategory.{u, v, w} A).map (coneToQuotient c.g_f) ≫
        (toHomotopyCategory.{u, v, w} A).map (connectingHom c) =
        (toHomotopyCategory.{u, v, w} A).map (-coneProjection f) := by
    rw [← quotientToCone_comp c, Functor.map_comp]
    exact (coneIsoQuotient c).hom_inv_id_assoc _
  exact (cancel_epi (coneIsoQuotient c).hom).mp ((h c).trans (h c').symm)

/-- The triangle of an admissible short exact sequence can be computed with any compatible
splittings. -/
@[stacks 09K8 "part (1), independence of splittings",
  sga "4½ Etat_0 1.2.4" "splitting independence"]
theorem associatedTriangleOfSplittings_eq (hfg : IsAdmissibleShortExact f g) :
    associatedTriangleOfSplittings c = associatedTriangle f g hfg := by
  refine congrArg (Triangle.mk _ _) (congrArg (· ≫ _) ?_)
  exact toHomotopyCategory_map_connectingHom_eq c _

/-- The triangle of an admissible short exact sequence is distinguished. -/
theorem isDistinguishedTriangle_associatedTriangle (f : K ⟶ L) (g : L ⟶ M)
    (hfg : IsAdmissibleShortExact f g) :
    IsDistinguishedTriangle (associatedTriangle f g hfg) :=
  ⟨K, L, M, f, g, hfg, ⟨Iso.refl _⟩⟩

/-- The triangle of compatible splittings is distinguished. -/
theorem isDistinguishedTriangle_associatedTriangleOfSplittings :
    IsDistinguishedTriangle (associatedTriangleOfSplittings c) := by
  rw [associatedTriangleOfSplittings_eq c c.isAdmissibleShortExact]
  exact isDistinguishedTriangle_associatedTriangle f g _

/-- A triangle is distinguished if and only if it is isomorphic to the triangle of compatible
splittings. -/
theorem isDistinguishedTriangle_iff (T : Triangle (HomotopyCategory.{u, v, w} A)) :
    IsDistinguishedTriangle T ↔
      ∃ (K L M : DifferentialGradedModule.{u, v, w} A) (f : K ⟶ L) (g : L ⟶ M)
        (c : CompatibleSplittings f g),
        Nonempty (T ≅ associatedTriangleOfSplittings c) := by
  refine ⟨fun ⟨K, L, M, f, g, hfg, h⟩ ↦ ⟨K, L, M, f, g, _, h⟩, fun ⟨K, L, M, f, g, c, ⟨e⟩⟩ ↦ ?_⟩
  exact isDistinguishedTriangle_of_iso e.symm
    (isDistinguishedTriangle_associatedTriangleOfSplittings c)

end Cone

section Rotation

/-- The rotation of a cone triangle is distinguished. -/
theorem isDistinguishedTriangle_rotate_coneTriangle (f : K ⟶ L) : IsDistinguishedTriangle
    (coneTriangle f).rotate := by
  refine (isDistinguishedTriangle_iff _).mpr ⟨_, _, _, _, _, coneSplittings f, ⟨?_⟩⟩
  refine (toHomotopyCategory.{u, v, w} A).mapTriangleRotateIso.app (moduleConeTriangle f) ≪≫
    (toHomotopyCategory.{u, v, w} A).mapTriangle.mapIso
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
        ⟨-𝟙 _, -𝟙 _, (Preadditive.neg_comp_neg _ _).trans (Category.id_comp _),
        (Preadditive.neg_comp_neg _ _).trans (Category.id_comp _)⟩ ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg (Category.comp_id _)).trans
      ((neg_neg _).trans (Category.id_comp _).symm))
  · rw [connectingHom_coneSplittings]
    exact Hom.ext (LinearMap.ext fun x ↦ (map_neg f.toFun x).symm)

private theorem negOnePow_smul_smul {N : Type*} [AddCommGroup N] (n : ℤ) (x : N) :
    n.negOnePow • n.negOnePow • x = x := by
  rw [smul_smul, Int.units_mul_self, one_smul]

/-- The map `(-1)ⁿ φ` from `N[n]` to `P[n]`. -/
private def shiftSmulGradedHom {N P : DifferentialGradedModule.{u, v, w} A} (φ : GradedHom N P)
    (n : ℤ) : GradedHom (shift N n) (shift P n) where
  toFun := n.negOnePow • φ.toFun
  map_smul x a := (congrArg (n.negOnePow • ·) (φ.map_smul x a)).trans (smul_comm _ _ _)
  map_grading m x hx := zsmul_mem (φ.map_grading (m + n) x hx) _

/-- The splittings of `(-1)ⁿ f[n]` and `(-1)ⁿ g[n]` given by splittings of `f` and `g`. -/
private def shiftSplittings {f : K ⟶ L} {g : L ⟶ M} (c : CompatibleSplittings f g) (n : ℤ) :
    CompatibleSplittings (n.negOnePow • shiftMap f n) (n.negOnePow • shiftMap g n) where
  s := shiftSmulGradedHom c.s n
  π := shiftSmulGradedHom c.π n
  g_s x := by
    rw [Hom.units_smul_toFun_apply]
    exact (congrArg _ (map_zsmul_unit g.toFun n.negOnePow _)).trans
      ((negOnePow_smul_smul n _).trans (c.g_s x))
  π_f x := by
    rw [Hom.units_smul_toFun_apply]
    exact (congrArg _ (map_zsmul_unit c.π.toFun n.negOnePow _)).trans
      ((negOnePow_smul_smul n _).trans (c.π_f x))
  decomposition x := by
    rw [Hom.units_smul_toFun_apply, Hom.units_smul_toFun_apply]
    exact (congrArg₂ (· + ·)
      ((congrArg _ (map_zsmul_unit f.toFun n.negOnePow _)).trans (negOnePow_smul_smul n _))
      ((congrArg _ (map_zsmul_unit c.s.toFun n.negOnePow _)).trans (negOnePow_smul_smul n _))).trans
        (c.decomposition x)

/-- The shift of the triangle of compatible splittings is distinguished. -/
theorem isDistinguishedTriangle_shift_associatedTriangleOfSplittings {f : K ⟶ L} {g : L ⟶ M}
    (c : CompatibleSplittings f g) (n : ℤ) :
    IsDistinguishedTriangle
      ((Triangle.shiftFunctor _ n).obj (associatedTriangleOfSplittings c)) := by
  refine (isDistinguishedTriangle_iff _).mpr ⟨_, _, _, _, _, shiftSplittings c n, ⟨?_⟩⟩
  refine ((toHomotopyCategory.{u, v, w} A).mapTriangleCommShiftIso n).symm.app
    (.mk f g (connectingHom c)) ≪≫
    (toHomotopyCategory.{u, v, w} A).mapTriangle.mapIso
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine Hom.ext (LinearMap.ext fun x ↦ ?_)
    have h : n.negOnePow • c.π.toFun ((n.negOnePow • L.d) (n.negOnePow • c.s.toFun x)) =
        n.negOnePow • (connectingHom c).toFun x := by
      rw [LinearMap.smul_apply, map_zsmul_unit L.d]
      exact congrArg (n.negOnePow • c.π.toFun ·) (negOnePow_smul_smul ..)
    refine Eq.trans ?_ h.symm
    exact (Hom.units_smul_toFun_apply _ _ _ _).trans
      (congrArg (n.negOnePow • ·) (shiftFunctorComm_hom_toFun K 1 n _))

/-- The rotation of a distinguished triangle is distinguished. -/
theorem IsDistinguishedTriangle.rotate {T : Triangle (HomotopyCategory.{u, v, w} A)}
    (hT : IsDistinguishedTriangle T) : IsDistinguishedTriangle T.rotate := by
  obtain ⟨K, L, M, f, g, c, ⟨e⟩⟩ := (isDistinguishedTriangle_iff T).mp hT
  exact isDistinguishedTriangle_of_iso
    ((Pretriangulated.rotate _).mapIso (e ≪≫ (coneTriangleIso c).symm)).symm
    (isDistinguishedTriangle_rotate_coneTriangle f)

/-- A triangle is distinguished when its rotation is. -/
theorem isDistinguishedTriangle_of_rotate {T : Triangle (HomotopyCategory.{u, v, w} A)}
    (hT : IsDistinguishedTriangle T.rotate) : IsDistinguishedTriangle T := by
  have h := isDistinguishedTriangle_of_iso ((rotateRotateRotateIso _).app T) hT.rotate.rotate
  obtain ⟨K, L, M, f, g, c, ⟨e⟩⟩ := (isDistinguishedTriangle_iff _).mp h
  exact isDistinguishedTriangle_of_iso
    (((Triangle.shiftFunctor _ (-1)).mapIso e).symm ≪≫
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).app T)
    (isDistinguishedTriangle_shift_associatedTriangleOfSplittings c (-1))

/-- The cone triangle of a homomorphism is distinguished. -/
theorem isDistinguishedTriangle_coneTriangle (f : K ⟶ L) : IsDistinguishedTriangle
    (coneTriangle f) :=
  isDistinguishedTriangle_of_rotate (isDistinguishedTriangle_rotate_coneTriangle f)

/-- A triangle is distinguished if and only if it is isomorphic to the triangle of a cone. -/
@[stacks 09KF "part (2)", sga "4 XVII 1.1.1" "DG modules over a DGA"]
theorem isDistinguishedTriangle_iff_coneTriangle (T : Triangle (HomotopyCategory.{u, v, w} A)) :
    IsDistinguishedTriangle T ↔
      ∃ (K L : DifferentialGradedModule.{u, v, w} A) (f : K ⟶ L),
        Nonempty (T ≅ coneTriangle f) := by
  refine ⟨fun h ↦ ?_, fun ⟨K, L, f, ⟨e⟩⟩ ↦
    isDistinguishedTriangle_of_iso e.symm (isDistinguishedTriangle_coneTriangle f)⟩
  obtain ⟨K, L, M, f, g, c, ⟨e⟩⟩ := (isDistinguishedTriangle_iff T).mp h
  exact ⟨K, L, f, ⟨e ≪≫ (coneTriangleIso c).symm⟩⟩

/-- A triangle is distinguished if and only if its rotation is. -/
theorem isDistinguishedTriangle_rotate_iff (T : Triangle (HomotopyCategory.{u, v, w} A)) :
    IsDistinguishedTriangle T.rotate ↔ IsDistinguishedTriangle T :=
  ⟨isDistinguishedTriangle_of_rotate, IsDistinguishedTriangle.rotate⟩

end Rotation

end DifferentialGradedModule

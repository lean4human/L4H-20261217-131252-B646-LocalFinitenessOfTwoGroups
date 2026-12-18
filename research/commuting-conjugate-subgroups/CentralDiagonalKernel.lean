import Target
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.Group

namespace LocalFinitenessOfTwoGroups

open Subgroup

private theorem finite_of_fg_of_locally_finite_kernel
    {G Q : Type*} [Group G] [Group Q] [Group.FG G]
    (f : G →* Q) [Finite f.range] (hker : locallyFiniteGroup f.ker) :
    Finite G := by
  have : Finite (G ⧸ f.ker) := Finite.of_injective
    (QuotientGroup.quotientKerEquivRange f) (QuotientGroup.quotientKerEquivRange f).injective
  have : f.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨S, hS, finiteS⟩ := Group.fg_iff.mp (inferInstance : Group.FG f.ker)
  have finiteTop := hker S finiteS
  rw [hS] at finiteTop
  have finiteKer : Finite f.ker := Finite.of_injective
    (Subgroup.topEquiv (G := f.ker)).symm (Subgroup.topEquiv (G := f.ker)).symm.injective
  exact f.finite_iff_finite_ker_range.mpr ⟨finiteKer, inferInstance⟩

private theorem locallyFinite_of_embedding
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (inj : Function.Injective f)
    (hQ : locallyFiniteGroup Q) : locallyFiniteGroup G := by
  intro S finiteS
  have finiteImage := hQ (f '' S) (finiteS.image f)
  rw [← MonoidHom.map_closure] at finiteImage
  let inclusion (x : Subgroup.closure S) : (Subgroup.closure S).map f :=
    ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
  exact Finite.of_injective inclusion (fun x y h =>
    Subtype.ext (inj (congrArg (fun z : (Subgroup.closure S).map f => z.val) h)))

private theorem locally_finite_of_kernel_and_target
    {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hker : locallyFiniteGroup f.ker) (hQ : locallyFiniteGroup Q) :
    locallyFiniteGroup G := by
  intro S finiteS
  let J := Subgroup.closure S
  let g := f.comp J.subtype
  have : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr
    ((Subgroup.fg_iff J).mpr ⟨S, rfl, finiteS⟩)
  have image : g.range = J.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have : Finite g.range := by
    rw [image, show J = Subgroup.closure S from rfl, MonoidHom.map_closure]
    exact hQ (f '' S) (finiteS.image f)
  let inclusion : g.ker →* f.ker :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective inclusion := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : f.ker => z.val) eq
  exact finite_of_fg_of_locally_finite_kernel g
    (locallyFinite_of_embedding inclusion inj hker)

open scoped Pointwise

private theorem finite_fg_commutative_pGroup {G : Type*} [Group G]
    [IsMulCommutative G] [Group.FG G] (hp : IsPGroup 2 G) : Finite G := by
  classical
  obtain ⟨S, htop, hS⟩ := (Group.fg_iff (G := G)).mp inferInstance
  have aux (T : Finset G) : (closure (T : Set G) : Set G).Finite := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert x T _ ih =>
      rw [Finset.coe_insert, ← Set.singleton_union, closure_union, ← zpowers_eq_closure,
        mul_normal]
      exact (Set.finite_coe_iff.mp ((hp.isOfFinOrder (by decide) x).finite_zpowers)).mul ih
  have htopfin : (↑(⊤ : Subgroup G) : Set G).Finite := by
    simpa only [Set.Finite.coe_toFinset, htop] using aux hS.toFinset
  exact Set.finite_univ_iff.mp (by simpa using htopfin)

private theorem locallyFinite_commutative_pGroup {G : Type*} [Group G]
    [IsMulCommutative G] (hp : IsPGroup 2 G) : locallyFiniteGroup G := by
  intro S finiteS
  let : Finite S := finiteS
  let : Group.FG (closure S) := Group.closure_finite_fg _
  exact finite_fg_commutative_pGroup (hp.to_subgroup (closure S))

/-- The diagonal map has an abelian kernel even if the two subgroups intersect.
The map into the centralizer is adapted from ElonSG's CC BY 4.0 contribution. -/
theorem locallyFinite_of_commuting_involution_conjugate
    {G : Type*} [Group G] (hp : IsPGroup 2 G) (A : Subgroup G)
    (t : G) (ht : t ^ 2 = 1)
    (hcomm : ∀ a b : A, Commute (a : G) (MulAut.conj t (b : G)))
    (localC : locallyFiniteGroup (centralizer ({t} : Set G))) :
    locallyFiniteGroup A := by
  let φ := MulAut.conj t
  have hφ (g : G) : φ (φ g) = g := by
    change ((φ * φ : MulAut G) g) = g
    have h : φ * φ = 1 := by
      change (MulAut.conj t) ^ 2 = 1
      rw [← map_pow, ht, map_one]
    rw [h]
    rfl
  let d : A →* G :=
    { toFun := fun a => (a : G) * φ (a : G)
      map_one' := by simp
      map_mul' := fun a b => by
        change (a : G) * b * φ ((a : G) * b) = ((a : G) * φ a) * ((b : G) * φ b)
        rw [map_mul]
        calc
          _ = (a : G) * ((b : G) * φ a) * φ b := by simp only [mul_assoc]
          _ = _ := by
            have hb : (b : G) * φ a = φ a * b := (hcomm b a).eq
            rw [hb]
            simp only [mul_assoc] }
  have hd (a : A) : d a ∈ centralizer ({t} : Set G) := by
    apply mem_centralizer_singleton_iff.mpr
    have heq : φ (d a) = d a := by
      change φ ((a : G) * φ a) = (a : G) * φ a
      rw [map_mul, hφ]
      exact (hcomm a a).symm.eq
    change t * d a * t⁻¹ = d a at heq
    calc
      d a * t = (t * d a * t⁻¹) * t := by rw [heq]
      _ = t * d a := by group
  let f := d.codRestrict _ hd
  have kernelCentral (a : f.ker) : (a : A) ∈ center A := by
    have h : (a.val : G) * φ a.val = 1 :=
      congrArg (fun z : centralizer ({t} : Set G) => (z : G)) a.property
    have eq : φ a.val = (a.val : G)⁻¹ :=
      (mul_eq_one_iff_inv_eq.mp h).symm
    apply Subgroup.mem_center_iff.mpr
    intro b
    have comm := hcomm b a.val
    rw [eq] at comm
    apply Subtype.ext
    change (b : G) * (a.val : G) = (a.val : G) * (b : G)
    simpa only [inv_inv] using comm.inv_right.eq
  let : IsMulCommutative f.ker := ⟨⟨fun a b => Subtype.ext (by
    exact (Subgroup.mem_center_iff.mp (kernelCentral b)) a.val)⟩⟩
  exact locally_finite_of_kernel_and_target f
    (locallyFinite_commutative_pGroup ((hp.to_subgroup A).to_subgroup f.ker)) localC

end LocalFinitenessOfTwoGroups

#print axioms LocalFinitenessOfTwoGroups.locallyFinite_of_commuting_involution_conjugate

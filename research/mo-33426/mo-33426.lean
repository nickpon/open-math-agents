import OMAStatements.S_mo_33426

/-! A 796-letter witness. The inverse table certifies injectivity on the 793 windows,
and counting the admissible supports proves they all occur. -/

namespace Word33426
open OMA.S_mo_33426
abbrev Good := {S : Finset (Fin 12) // S.Nonempty ∧ S.card ≤ 4}

theorem count_good : Fintype.card Good = 793 := by
  let F : Finset (Finset (Fin 12)) := Finset.univ.filter (fun s => s.Nonempty ∧ s.card ≤ 4)
  have he : Fintype.card Good = F.card := by
    exact Fintype.card_ofFinset F (by intro x; change _ ↔ x.Nonempty ∧ x.card ≤ 4; simp [F])
  rw [he]
  decide +kernel

def windowGood (w : Fin 796 → Fin 12) (i : Fin 793) : Good :=
  ⟨window w i,Finset.image_nonempty.mpr Finset.univ_nonempty, by
    simpa [window] using (Finset.card_image_le (f := fun j : Fin 4 => w ⟨i.val+j.val,by omega⟩)
       (s := Finset.univ) |>.trans (show (Finset.univ : Finset (Fin 4)).card ≤ 4 by simp))⟩

theorem certify (w : Fin 796 → Fin 12) (inv : Finset (Fin 12) → ℕ)
    (h : ∀ i : Fin 793, inv (window w i) = i.val)
    (S : Finset (Fin 12)) (hn : S.Nonempty) (hs : S.card ≤ 4) :
    ∃! i : Fin 793, window w i = S := by
  have hi : Function.Injective (windowGood w) := by
    intro i j he
    exact Fin.ext ((h i).symm.trans ((congrArg (fun s : Good => inv s.val) he).trans (h j)))
  have hbij := (Fintype.bijective_iff_injective_and_card (windowGood w)).mpr
    ⟨hi, by simp [count_good]⟩
  obtain ⟨i,he⟩ := hbij.2 (⟨S,hn,hs⟩ : Good)
  exact ⟨i,congrArg Subtype.val he,fun j hj => hi (Subtype.ext (hj.trans (congrArg Subtype.val he).symm))⟩


private def packedWord : ℕ := 0x11114322214513333015116622521646636154064222201604305555402136062353362455a5703a31865bb5803b31966823b40baaaa71920a686802715a3bbb704732966a05a4280a0a24751b207676905915a0b36b5489a5a37a693474862b749999a04a3276681b999385175076a6a23845809369549ab789a272781b4b21b6486091b23b01717b6a52a070724951b50b69690281b06a468128481a23a01b1ba6952938ab85290b0b24851a5473b51a20b6b680581593a45869a18bbbb43869b3959874576370b54b782a2ab197773b1470a89ab5b38b6a3484962784aaa39b7952a3914a08b78583a86734a4b6071965775903731a6476081a65885a03831b65995b03931766b23901a1a92927ba7094183945708368528080b25a87a3b25b98b37257a973840877774a926b469129491b66a12a4a172370181876b527090924b51823801919867528371480b9ab28289174721764960a17b2b298790b41a3b4590a36a5671a8888375192394098884ba2674b49826a4943b6793757ba456666051232044443520563410000

def word (i : Fin 796) : Fin 12 :=
  ⟨((packedWord >>> (4 * i.val)) % 16) % 12,Nat.mod_lt _ (by decide)⟩
private def key (s : Finset (Fin 12)) : ℕ := ∑ x ∈ s, 2 ^ x.val
private def rowOffsets : ℕ := 0xc6b1ac6b19c6718c5f10c430fc3b07c1affbe2e2b8ae1b82d9b62d1b2ab4aceaca968fa2272972328ca318c2298a22186a0480dfc7d5df761c26b1826057a5cd5d559404a9003e4e3334a3234630e400
private def lowRanks : ℕ := 0xffef78f37da9ef5d28ce7995eb2c65c248d4be2853812446e6eb5fb1e750adc6cf68e345a9960c5cb2845892031c2040
private def packedIndex : ℕ := 0x5c62a75d708ad5a1ed7f1f47c8a56a738377407a6894d73e080781d374fc19cfa3ee074f9690d5d87b0b30729e389ba9cc580d85baccdc16672601b77716f4fe9d605d9acab18a1993602f358629247e35c2455e59564fd5f85e561172f598300b57d9f515996365fb44c2725cb617508af511849ca84d140c19718e48726472854a618d5616205314bb1a185ae5c929b26ce6d5b5cd252c2671c587c7fadd1ab01ef391eeb0c385b079684e5680a00c82596e094f10b61dbc27a82629bd96977a64d45e58b19a7f8341f0c57a1960aa6a9b9ba6f27d187dc262fe194f50946671869b67b6c52fa70428b46d5b415c962558936dbb44a8138df9ad978ad61c7185c8460f83a806216e369fa7e19d8761ead210afabf86dc776ec467a9c191da7219f89da59aa6b7462668d735ca64340c333a25ab4f933dd60aa63305a41aa928b1ab55675151aa3095094d5354853406aa416690a55b4010295255510e057cde6104b5d0df48de95142c496a8a9da851ce17091f59e8c7894e8e2c9475e1a29264815e5198312a891244e4ae650d04c8f63c6fe67346a0b3941a14ac5d64f4bacc2ae031a2cf31266892ae80aaf06c5081924a41680ad2c7ae394b4522c6a91a44f7a8518e8b2a463b6a68d7028e5529f479b9812749405a944afa194f781de775b8b4668815c1a3d402b8ad949dfb2acb2c287412d05755c60903a22b022593648cd1847517c60699646682d22a15aea6c911cc6b6333cc2e3d83c748f48c8767c48e651659147722c3b0e9371b423589399ea7b3c421558434ce617f8743e29543931ab09c4e934960223f97d26d7c8ba2f755389e66258cbc1ae94af2312edf2851161b230a4ebb7cdf43c9fd7f05574dac4c84272e770fd510f8b9260f71050741aab8b595752769e0282e0b70f44043d102e8992351595e463fc8c26a562225e50d61289289319111486908ef33160204c9210833ba21a8ca65265f11a2228cc831da73aceab1db166e5d7a216ae2c83b5e7a912748a173b2b992ea5a9a36711c38d08590ec124ce86be373d4cb7968b200922408f7c235520e96b9b0599e478cca2451b471e639ca54843911c78290e61218f638871363e508331b9299390d6306f9f93b4d92a6364d4327d9f1bea12833c0d3112cda849d9029620a971c5ff5d8aa2a0a7a8990080d29063f980721ce982a52f4c0708020c4d4c55ee2382e0131805b4ef6bd2d9bdc06bf807056d4012e9bf6f2baadeb6addbb01ab5b01c1416beaf1bf2f3b56f8b7303b6eeb066fbbe702c10170600ac3ae7c42e1bd413027080531504003b82df02ed2c3ee2b630db9aff02307c5316ba31103c0204811c26edb8ed7c0306b940cbc31703b13c330ac4aee006e40370bbbf1800000

private def rank (k : ℕ) : ℕ :=
  (rowOffsets >>> (10 * (k / 64))) % 1024 + (lowRanks >>> (6 * (k % 64))) % 64

private def inverse (s : Finset (Fin 12)) : ℕ :=
  (packedIndex >>> (10 * rank (key s))) % 1024

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem check_inverse : ∀ i : Fin 793, inverse (window word i) = i.val := by
  decide +kernel

end Word33426

open OMA.S_mo_33426 Word33426
theorem OMA.solution : type_of% @OMA.S_mo_33426.main := by
  refine ⟨word,by decide +kernel,by decide +kernel,?_⟩
  exact certify word _ check_inverse

module

public import PeakReview.Proofs.MixM4.Part0044

/-! Mixed root 4, leaves 883235 through 903229 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrllrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6f583ca7b38d80f0ef2c18f999b0e7987663d380eb939c61dcc03ce38e61d9c6cd86ce36c07a6d873a0f33670e66cc06ecc3669d66c0758ecd8d8e703ce361d9c6cd8738e700e76607b636871d9c3560f987c879b473a0e0fa74738707b31ec70771b0f4e800f2966e33c4e747386b873cc3c03a7b337383ac3606f3343a79c71cc0f0f6618f5c6c738738e703a76707a66c3ad635c03cb670d9c7381dad9801b786720
  decide +kernel

theorem part_llrlrrrlrrlrrllrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrllrrl part_llrlrrrlrrlrrllrllrrr

theorem part_llrlrrrlrrlrrllrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrllrl part_llrlrrrlrrlrrllrllrr

theorem part_llrlrrrlrrlrrllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlll part_llrlrrrlrrlrrllrllr

theorem part_llrlrrrlrrlrrllrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ae539c5736d0b0d56ca9b68da2cd6b46b5a45a0
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ecc39d9b1b03c37668635a5b63631b2e9c46cacd5474cd361b35b0d9ad03b1d33b3861d6371d8e06cb53568c3c71e31d9b346cd81b3636d9a0dce1c367474ec06e67236cd8d8d9b1c073acd8e703c71cc759b3661b36c036b3667206d9b0dc336b46c4d5ce26c5ada6c535a86b4b569a1b1ab5a8d6a2399cc73876339c1b1ad36366c27365536a8e69b4399b1cce60e9ae435a9b3586b6366c10f6386c69b2b69c370d51d398e4d8db1a4ecc738e70758ec7606b64d6c86d9b0db0c0d6b46d6079c34ea9ce1b2e4c8ecd86769c390f4e19e70d1d9b0e3b6361c0d5a9cb36586ad63659ce8b060
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7663b6360e9da6c0f2e475a0eb91da1e3c0d7326c6b4b46d38d6835b26b6439d1b1b63476339a1ad368728ece636c1da6d06d536c6c365c9ad1b636c07b1cd876383b66c37036d3671b386d9c0e6adc81b565b35a1ce01db1d83b4e0db386db1d80f66c1f4e079ad86e0f6c6d801b638b4d6745a366ce1b3616c9b369b435b360cdc435a6ad46cd8cd936c6d19ce206cd66b0d9acd41d38d96a67386b0e59b64d86c6d8e36636c9b0d9b183a71b9c361b398e599cc0e6b46d35a0d9c0
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrll part_llrlrrrlrrlrrllrlrllrrlr

theorem part_llrlrrrlrrlrrllrlrllrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1acd6ca6ad435a6c6e3864d695ab4d686b98adb146cd3669b0d0d9b361b5a366c1ace706b35a399ac35a6ad1b635a0d5a9b2d0399b2e4c9cb4d69a8cd9b1b1b6386476cd86d9b034da6b51b36872d9b06b39b00d696acd5a1ad4b59cb10
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad2d59ab0d696acd5a0b64da56ad4da1ad32e56ca6b419b88b6569cad1ab4d5a86ad3715a35a6cad4196da36b429ab4d68d69ad0da5729ad1ab4d5a0cb6b46cd6a143665acd5a1aad6466e26b4cb656e29ad0d69c5b2e9d1362339d116b4d95a366ad43596cd838e6b46d684d9ac56b629ab51b4ae5357286b362d66d6135a2da56b66326ad941b1ad356a396ad4230
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4d6d1ac6a36719b866b698d731b0366d1b36c66e1836c6c96d35ca1b64ba4396d4c71ad935a359b2d06b56cc706cb68d6399b530d96cd88d6d31c6b98d63573301cad94d6a366c5a9b58d0d95ad8a72b651ad94d9b17280db361b5ac1c6b669b3360e1b35a366c66d4d0d9b1b366c6074b6b58c635ac69b61b68c6b3634d6b1b6236a6cd86da00d9b1b361d8d9b06db1b606d96d1ad6c0d6c8db19b86b6986d731ac0d9b46cd36c66ce0d836b61b625b4d6ca1b6712e6606cce4d9b1b361cd9b035b38cd8d6b071ad9a6ccd8386cd69b1a366c66d4d66c0d9b1b366c600
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrllrl part_llrlrrrlrrlrrllrlrllrrrllrr

theorem part_llrlrrrlrrlrrllrlrllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrlll part_llrlrrrlrrlrrllrlrllrrrllr

theorem part_llrlrrrlrrlrrllrlrllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7638f18ecd8366c6d86d8e1d9b1b361b66c0378ce46b9c6c6e1b8dc380e759b0738e63b3606d678ce40db361b66c16c9aada9b4356d3682dc466cd8e6366c6c32da6d14daa6d1b4da1b36366c19735a369ad0a1b6363364db361b19ce23366c699ccd9b0e9cc361b4d2d6c9b611b039a6d935694766c33b670db606d07339a3cc6766c306b4b566ac35a5ad320
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrll part_llrlrrrlrrlrrllrlrllrrrlr

theorem part_llrlrrrlrrlrrllrlrllrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad8d9b0d5b360cd5359b4733586b4da36c6d06c73a88d9b31b61b36361cf06d35a36b426b4e3671b1b983a6e4359ac6b4d684356a666a6cd8d9b0d9b1b0e33a7451b638d98db46c366c4d9b1b1b986d8d8e1ad935a86b4d68dad83036d1b5a0e70
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b5636b0
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cdc2cdc9ad9168d69ad1ad4d6a169ad2d698d699ad4e0b436c6d169ae4d68b46b535a8d69ad60b4d699ab5361ad3356a6d05b20
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d94d9acd1b360d9726ad1d3a0db34d9b06cd87639986d8d98dac1ce59ac36c1ace35a6cd836cd8366cc75835a6d31ad35839c0dce334d9b19b8dc39c0d66ce33671ce01b596cda1b06b6c4d973363236cb5b0d61ad90e9b471b36836d19c9b4cd6359b06d8e80
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b59ad0cec4d6c9b1acb46b360d6b46b58366cd8c6d9b06cd66361b4b5a4d696cc8366c65ad8c9b34d9b0ad9ac51ae632d9ac4d66cd856d8a1accd9b1b61b34d9b039731b0cd9b1b16b6389b3399c32d9a6cd8506d8db0e70db1c3666c66cd636c1b66c36c0e9ad1b4d6830d6a6cb5a51b4d6b61ac6a1d8d8d366d076339356a6b3561ab5366ad01ad693568d99acb6835ac5728da66b58da1b46cd8b59b2d80e6c5b5a3589b3632d6cc646cb5b0d636a66b5a368365b4d88369b1c716d2b6535a86cd9b0db0d68b695ad8a6d2b6500
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrrlrrrl part_llrlrrrlrrlrrllrlrllrrrrlrrrr

theorem part_llrlrrrlrrlrrllrlrllrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrrlrrl part_llrlrrrlrrlrrllrlrllrrrrlrrr

theorem part_llrlrrrlrrlrrllrlrllrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrrlrl part_llrlrrrlrrlrrllrlrllrrrrlrr

theorem part_llrlrrrlrrlrrllrlrllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrrll part_llrlrrrlrrlrrllrlrllrrrrlr

theorem part_llrlrrrlrrlrrllrlrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x771b83966cd83732d2d698d65c1b3638d98d6a6c0ecd8d8d9b07666c6cd81d9b1b361b36366c0dad8d9b0d9b1b3600ecd9b0e6c1d9b079b361b60ecd81e71c8ed8d0f39b0e7076cd86c03659ce8b1b4da2cd6c9cb645a1b2ce9c58e65a6cb64e5a2d0366cd1b3668399a6d9b0d8cd472cd8d9b136c71b31b86cd8873398db1a72ce9c341cdc1ce0
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrrl part_llrlrrrlrrlrrllrlrllrrrrr

theorem part_llrlrrrlrrlrrllrlrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrrl part_llrlrrrlrrlrrllrlrllrrrr

theorem part_llrlrrrlrrlrrllrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrllrrl part_llrlrrrlrrlrrllrlrllrrr

theorem part_llrlrrrlrrlrrllrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrllrl part_llrlrrrlrrlrrllrlrllrr

theorem part_llrlrrrlrrlrrllrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlll part_llrlrrrlrrlrrllrlrllr

theorem part_llrlrrrlrrlrrllrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd5a6b4366b4d60
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cb5a6b4365b22d96b3586cb644d696b4d686cb6c45b2d69ad0d96c88d6a6ad46ad53995b3286d35a366b5069ab4d5a3569b2b4359ad1b356826ad5355aa36c715b638a6ce2b9b1d850d69ad1ab54d56a8398d5a6ab46e3b0ad4d9b15a86b4d68d56a72ad410
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a355a9ccad50d6c5ab4d5a8335a9ab51b2d5a84d5a6ad1ccad53656a86cd8b56a6ad419ab5356a365acd582366c6d859b8ec29b6362cdb1b6146cd8d69ab50d9b360e4d35a6b46cd985366c72b94e57321b366d07269ad356b0d9acd60a1ccae653995e38a367166cd8b1b6362cd9b361b3616071acd58d59cac3566ad1ab4dc56826cd8d9b0b366c6d85369b166cd8db0a366c732e99365d388736369ad419a6b4d672c36c6acd5829b36359ccb64366c6cd5a82d35a72cd61b363566ac1436c715d8e29b38aec7851b39c366c2cd9b361b361636cd86e166cd9b0d9b0b038d5a6ad1b2b36561ab4e568e715a74da2b410
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrll part_llrlrrrlrrlrrllrlrlrrlr

theorem part_llrlrrrlrrlrrllrlrlrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72d3b361b8763c0db5b071b31b36366cd8c366c6cd80d9b19b31b2d986cd8b64d5b21b536a336a9b518d9b19b3630d9ad173359a8c6b4b66c700d9b8b935a733466d9a1b381b34d9a3335a64d9b1b361b36366c1b1b36366c399cc1b38d9b0d9c6cd8335a6b4703669cc59ad29ad368d69b4366c6cd83359ac6b35868d9c6ce1b3367066b4d5a34036758d9c7381b2d9358d9b19b3631b2d9835b26b1ccb66c6356cc07963666b531b2c6ccd5a98d9980d69d1b3626ce35a6d06cb5b135ad88d6a6b5136b1ad35a1cd6b41ad4d681cb9c4dd235a6b46b536a26e38d69ad00
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad3668b66c71b31b3635a366c1b638399cc6d8d85b368d9e0d9b1b3835b1b3686ce6c0e90da96b36a6c6c8d6c706e363670b6761d1b38e1b4d8d9ac39b1b074836b1acd986b968d9a73636074c6dd236a5acdb1a20
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrllll part_llrlrrrlrrlrrllrlrlrrrlllr

theorem part_llrlrrrlrrlrrllrlrlrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b2b5a71b3626ce35a6b41b3635a4e9b61ba1b2d935a06d4f48d9c69b2d69b00d78d8e6c369b0e7387361b360e9c672c3b3a70db076706cad94db586c3a716e26ad1ce03569ab46cf21b369c672d9c00
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrlll part_llrlrrrlrrlrrllrlrlrrrllr

theorem part_llrlrrrlrrlrrllrlrlrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce33663b1b1cd836731b368d9d0d9b1b380d69b1b4d86b4da35b26d03666cb64db1c6d8e06b34d69ad0d669ad35a036cd86b366c6ce1b606ce3670da6c6d3606d99cc359b1ad36035a746b4e8e54d69d1b3621b35a7940d9b1c6e1d9b1b606cd8db60d9b1b0e66cd86ce81b66c71cc366cd9a636d9a0d9b1b01d8ece0db1c6e1db1d035d3671cc06cd8d9b0ce6c6d84dcc6d19b3636c30d9b1ad1b361cc6ccd636c346cd8d66b4366c6cd683670d9b1ad35a1b366b073036717326cd8cdb1c46cd3366cd86b61b0d9a66b66c368c06d38e55d38a738b950d9ad4d680
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1acd999b331b1ad23a746ce2e994da71ca86ce9d03ac753ce360751cf231ab671356ce2366c3569b06b358e9c576389cabb1c4366b4d680
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrlrl part_llrlrrrlrrlrrllrlrlrrrlrr

theorem part_llrlrrrlrrlrrllrlrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrll part_llrlrrrlrrlrrllrlrlrrrlr

theorem part_llrlrrrlrrlrrllrlrlrrrrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b371b18d66db1b0366c6c366c66cd89acd8cd66c46cd8d36366c69366c6cd86d87386cd8d9b0db086b4d68d9b1b1cc6cd8d8c0d9ad3a1b35a70366c6cdc6c61b36366c1ad36568d69ad0d69ad1ad35a073835d1ac6cd86d8b6c6c473398da35b31b1ccce5a06d66b0d6d88d9b1b361b97386c06e358cd9ac636c6d85b3635b08e7473a1b1b363706b4d635a6cd82d9a6cd84369c5ad389ce2db27446e370d366b1c8d9b361b705b39c35ce081cda8db41cb66b351371b174d6b08d66c726b36668d9b10da74b66b3511b35b31b1c83656738ac6ad6a35a8b4d96b1ad2d691686cad39b15a3569b2d35a2b5039c0
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd9b18d6b4e66c0d9b1b0e71a6cd8798d9b03666b636366b06d99b31b06ccdad360db33635a06d2d9b344dc6c5ad98d99b308dd274cd39c730d9b10da72d9b311b35cc6c7480d5a6ccb991b1bc8d696b4c35a1b35a36366c6c1ab658b66b4b44d9ac5b3621b38b66c4d9c5b388cd9b16cd89b362d9b11b360e65cc9ab9919b362d9b136716cd88d839c59ce2d16cda2d366b17226b4d5a2d9c5a6d368b6440db1d1c9ce30
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrlllll part_llrlrrrlrrlrrllrlrlrrrrllllr

theorem part_llrlrrrlrrlrrllrlrlrrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b670d8e4e99b58e1b362359b331ae6361cd5ad03672db0d8db11b8dc3399b631acd80d95b361ab66b416e26cb6365ad0b9c46cd366c6cc3369cd6135b319ad9a21acd8b9c4d96d89ae466d362366c6cd86d9b066d35a36c89ad3635b360e359b1ad6840d69ad0e5b626cd8b9b11b3634d5ad1b3621b4e5b5a2366e6363906acd58e7166e368b0d59cac6b4d95a06396d4c71ae64d68d5ccb41ad733186d8b6a35c8d9cc39b45b98d88d74c71ae635c8d5ccb01b4b4d68e671cb0d9ae16b589b2d91ad8ce636c5c81ce1b362dc4d732c68d6ac6cd89b6b039b45b539b09b4d8b711ad35a37135ab1b3620d5a9b2ce586acd58dc59b8b030
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrlllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738cc
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrlllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72e35c8d6c3a6b585b98d88d731c6b9935b388d5ccb40d9b16b35a1ad8d9b1b360b66c472ce5c366c3a6b585ce2e64d732039c5738a6ad46b935c8b59ad13716e21aad5356a366c56cd8b1b8ae78503a6b616b998d89b362e646e6362e6c4d5ccb46cd886ad98d9b1b360b99a6ce39873704da6b6685ae663708e6b45ae66371b426e6362e6c41ab5359ac359ab1ab39580
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrlllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74b69ccd13a5d1ae46d4d66cc235cc6c727339c35b49ad903726b4b66cd846ce9c6e86d20db1d856a6ce2b651b4b66c4d96c8b69b5135b16cd89b2d6c45ae935ad221aad53995aa36659b29b6362cdb1cc5035ab51733939c26d3666b0b57331ce8472db1366c5cd886d9b1b1b360d69ad3535a6b40cda72dab441ab3563566cac3566ac6acd9580
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrlllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrlllrrrl part_llrlrrrlrrlrrllrlrlrrrrlllrrrr

theorem part_llrlrrrlrrlrrllrlrlrrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrlllrrl part_llrlrrrlrrlrrllrlrlrrrrlllrrr

theorem part_llrlrrrlrrlrrllrlrlrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrlllrl part_llrlrrrlrrlrrllrlrlrrrrlllrr

theorem part_llrlrrrlrrlrrllrlrlrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrllll part_llrlrrrlrrlrrllrlrlrrrrlllr

theorem part_llrlrrrlrrlrrllrlrlrrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce3a39c70d9b1b361b366c0e9366cd1acdb4d81b36366c1ad35a365cc9aba710d9b1ad35a81ad8da0e9b1cdb074ce6c1734db436b358760d69b5a46d3b0366c6d4da1ad8da6d036c703ac6b399b381b68735b4370749b336d8d836cd0d9b1d0d973389b369b186b4d6c359a6cd8e606b535cc8d9b3035d31b606ce62d69cb4367316cd88d9ad35a1b66b06cd8d9b0d9b1b3606d9b1b60eb60d9b1b361b36366c06cceb60d9c6ce1b38d9c0db6361da1b36366c366c6cd806b4e80
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4da6cd8d9b036cd9c0b96d8d9b1b3609ad9ce10e9b4d9b1b606db3817366ccd9836e608d9a6b46b93586ce65cc732e41b8d8d5a6cb64366c6b35a06ad9a366c731b67039aba668399ce1b3586cd8d9b01b4d8cd9ad358366c6cb64d6c86cd8d6a6b40d9b1b6c361b399a6e60738d8d969b2d0d9b1ae35b006d3a0d726cb46cd8b365a1ad365a35a72d06cd9b1b360d969ccb646cd9b0d9b36036c6ad5a36731b3602da6cd366c1ae998d9b1b31b36366c06e39b5a04d9b2d935b21b66b06cd8d9b0d9b1b3605b366c6cd8399a6cb61b36366c36c6cd80dce1ab668e67386ce6020
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b5b0e399a6ce60ec71b38d9c366cd80da71b3587638e71cc6ce700db1c359ac6d26cd6c9ad06d35a6b0dad35681b93672366c66d6c6b01b2e535cc8e666cd8e6c31b335b1ad860d69ad1b2db1c4d6d3881ae636c0d9b316b4d96874d6c2d9b4c46d6a6b43b0dacd5a1e0d9a6d9ac1b56a6b50ec0da6d1b364da1b368db26d03a740
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrllrrl part_llrlrrrlrrlrrllrlrlrrrrllrrr

theorem part_llrlrrrlrrlrrllrlrlrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrllrl part_llrlrrrlrrlrrllrlrlrrrrllrr

theorem part_llrlrrrlrrlrrllrlrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrlll part_llrlrrrlrrlrrllrlrlrrrrllr

theorem part_llrlrrrlrrlrrllrlrlrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d9b1c730d66cd8d6c366c6c0ec35ccd371c78c1c39c738798ce70738dc3ac7606b4d98d9b30726cd8d9b0d9b1b0c9b6673139ccd3236c9e4d90da7361cce60d699ad386ccda6c0e70d69b2b46cd56a1b355a366c1b11b398d8dc6c366c6cb1b360da74399b1b1ccd86c6369b46cd86cd8d9b0738b9b136366d16cdac26b4369b46cd2d9b135a07386cd5a8d9b0d9b1b360dc6d683073370e4da68d9b1a6366c6ce7907367381ad9b0dcc1b36399cc39ce360dc0e9d19ca3715b29b58db0732b4e706cec6363751b0d9b1b34b46ce60db1b8399cc73a1d8ce707364e5a180
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d2cd6a6c6d23674c6b60db1c6cc6b4d68d699ad30d69ad06cd69d0d9cc0d6da1b661b363b06cd5a366b4366d1b41b8d86cda6c6359b3731b0366c6cd60e717389b4e2e9c46ccd8cd9b1b18d9b1b619b3670db0c1ad35a3665b326cd8b66c40d9d3a1b3603b29b3a7435b06b5a6c6b4c5b3623a66b4e873369c06d9a6c3669b361b34d9b03a6ccd9a0db1b36366c1b5a837951b0d66cd366c1b6686d8e1b336398d9b1b1b86366c6d87638738d9c37383835a6b46cd8dc6c1b2e4d8d99b31b80d999b36346cd3366c686ccd98e71a7301ae98d7300d6b4da368d9b1b41cb4d69b1b26b4d68d69ad01d2d96c9ad90eb63b01d731b4373369d0d9d380eca6ce1ad96cc96b48d9d3a1ae600
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrlrl part_llrlrrrlrrlrrllrlrlrrrrlrr

theorem part_llrlrrrlrrlrrllrlrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrll part_llrlrrrlrrlrrllrlrlrrrrlr

theorem part_llrlrrrlrrlrrllrlrlrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74b4d8d6a6b46a6b64d68e710e66b4e8d4e9d1ce20
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d35a6ad0d9acd60e6366ad46cd84d99ab4d686cd69ad0731b356b0d9ad08e65cc9b2e991b3634d9b1b618d9c9b3635b0c1ab4d5a8e666ce26ccda7106cd8d9b06b35639c59b8db0b0d66b4738b369c5a0c6b39c5b236c6c6d3633660d5a6ad46ce36719b30369b0d966cb1b4d6c2d36b1686ad3568db2745a6b53a8b418366c6cd866cd8db0c6d98db0cd9b1cd861acd68d9ad435b1b360db1e0d6b1b35686cd9b0635a6b46ad3566a1ad368d69ad41b361ad35a355a9cacd435a6b4d5a0d80
  decide +kernel

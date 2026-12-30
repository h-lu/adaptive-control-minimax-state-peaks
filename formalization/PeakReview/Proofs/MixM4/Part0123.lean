module

public import PeakReview.Proofs.MixM4.Part0122

/-! Mixed root 4, leaves 2413854 through 2433616 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrrllrllrrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x733669b0b671b3636684e66cd85ce3669b08d9b36173359b09b3670b66cd84366c6c6cd8d9b06cd8d9b0d6cd81b38d9b1b360d66c6cd8d9b01b46cd8d9b1b360d9a6c6cd8d9b0399b34d86ce366c6b40db03671b363585b36366c6cd8273359b0b671b36358473359b0b671b363584d9b36173359b086cd8d9a35a366c6cd872d0d9b1b36366c1b34d8d9b1b360368d66c6cd8d9b06cd8d635a1b38d9b1ac366c6cd8d9b01b40
  decide +kernel

theorem part_lrrrlrrrrllrllrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlrrrrllrllrrrl part_lrrrlrrrrllrllrrrr

theorem part_lrrrlrrrrllrllrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlrrrrllrllrrl part_lrrrlrrrrllrllrrr

theorem part_lrrrlrrrrllrllr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrrrllrllrl part_lrrrlrrrrllrllrr

theorem part_lrrrlrrrrllrll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlrrrrllrlll part_lrrrlrrrrllrllr

theorem part_lrrrlrrrrllrlrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x738d8
  decide +kernel

theorem part_lrrrlrrrrllrlrrllll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83366c6cd86cd8d9b04e71b1b361b36366d8db01c9b39c366c366c6cd830d9b1ad1b36366c19b36366c366c6cd826cd8d9b0d9ad8d6c1b36c6d80d9366c6cd86cd8d9b636c068366c6cd86cd8d9b066cd8d9b0d9b1b360c6cd8d9b370366c6cd83366c6cd86cd8d9b061b36366c366c6cd83366c6cd86cd8d9b06366cd8d9b06d8db0db1b606cd8d9b06cc6cd8d9b636c0d9b1ad360c0
  decide +kernel

theorem part_lrrrlrrrrllrlrrlllr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83367386cd86cd8d9b0639c7386cdc1b369cd8369b61b36c06e31d3a39c39c738366c6cd9b1b360390d9b1c6c99b3635b0d9b1b3609b3636364d4d9b1b361b366c6cd8366cdb01c8366c6c6c9b36366c359ac1b1b36c36366364d9ce1b636c39c1b36366c0d99b381b3636364cda6d86cdb06d86c9b20
  decide +kernel

theorem part_lrrrlrrrrllrlrrlll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrlrrrrllrlrrllll part_lrrrlrrrrllrlrrlllr

theorem part_lrrrlrrrrllrlrrllr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3636366c6c2d9b1ad1b36366c1366c6d1b363619b36366c366c6cd823666c9b38d9b05ccd93671b36366c0d8366c6a6cd8e5c86cd8d8d9366c6cd86b3606d86cd8d366c6c6c8e0d9b1b1b36366c1b36366c366c6cd81b36366c6cd8366c6c6cd8d9b01b61b36366c6cd82d9b1b1b36366c1369b1b36366c16cd8d8d9b1b36086cd8d9b0d972396cd86cb90d9b1b361b36366c1b36366c366c6cd80db0d9b1b361cb61b36366c39686cd8d9b0d9b1b360d9b1b361b36366c06d80
  decide +kernel

theorem part_lrrrlrrrrllrlrrll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrrrllrlrrlll part_lrrrlrrrrllrlrrllr

theorem part_lrrrlrrrrllrlrrlrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d366c6cd86cd8d9b063666cc6cd8d9b0726ccd9a366c6cd830d9ce1b361b36366c19b3636738366c6cd831ce3639c6c366c6cd9b0366366c738d86cd8d9b0720d9b1b361b36366c1b36366c35b3606ccd98d9b1b360d99b31b36366c06cd86cd8d9b0d9b1b0cd9b1b361b36366c18d9b1b3706cd8d8726cd8d9b0d9b1b360c0d9b1b361b36366c19b36366c366c6cd826ccd98d9b1b360d3666cc6cd8d9b046cd8d9b0d9b1b360cd9b1b361b36366c1366c738d86cd8d9b0726cd8d9b0d9b1b360c1b36366c36cd8366c6cd86b4359b31b36366c1b3366366c6cd80d6c366c6cd86cd8d9b06cd8d9b0d6cd81b33668d9b1b360d9b1b361b36366c06cd80
  decide +kernel

theorem part_lrrrlrrrrllrlrrlrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce366c6cd8366c6cd8d9b0366ccd86ce3666cc0d9b361ccd9b1b06b670d9b380d9b1b361b2d986cd8d9b0d96cc1b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6c366c6cd86cb66c0d9b1b361b36361b36366c366c6cd803672ad46acd995ca86cd6366ad0366c6c6cd8d9b06cd8d9b0d9b1b3606cd8d9b1b360d66c6cd8d9b01b38d9b1ad0d9b1b36366c0e66b4d8738d9b1b01b66c39c6e0d9b3361b8d8366c6cd86b66c1b36366c35a0d9b1b361b3391cb66c3666cc1b36366c366c6cd8366c6cd86cd8d9b006cd58d9ab50d6c6cd80
  decide +kernel

theorem part_lrrrlrrrrllrlrrlr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrrrllrlrrlrl part_lrrrlrrrrllrlrrlrr

theorem part_lrrrlrrrrllrlrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlrrrrllrlrrll part_lrrrlrrrrllrlrrlr

theorem part_lrrrlrrrrllrlrrrll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c365c8e5b361b2e4366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0e5b3606cd8d9b0d9b1b360d9b1b361b36366c03671b36366c19b36366c6cd826cd8b66c4e71ce1738e708d9b16cd89ce39c2e71ce10738d9b1b0cd9c6cd8d6c135a6b46cd686cdc2d9b11ad8b66b4366c5b36203969b2e472d365c86cd8d9b0d96c8d9b1b361b2d906cd8d9b0e5c8d6cd872e4366c6cd86cd8d9b06cd8d9b0d96cd806ce366c6cd83366c6cd8d9b04d9b1b36366c1c9b36366c6cd830e71b3636866ce366c6b426ce366c6b60d3671b36366c180
  decide +kernel

theorem part_lrrrlrrrrllrlrrrlr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6e62d73135cc5ae708db16d89b36366c3968d69cb40e66b4d85ce366c6c2738d9b1b0b671b3635a11b3662e66cd84e66ce173369b0835cc5b36709ae62d9ce11b62dcc4db16e621ce366c6c2d9c6cd8d9a139c6cd8d85b38d9b1ad08d9b3617335a6c273366c2e66b4d840
  decide +kernel

theorem part_lrrrlrrrrllrlrrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrrllrlrrrll part_lrrrlrrrrllrlrrrlr

theorem part_lrrrlrrrrllrlrrrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce35a6c339c6cd8d84d96cd86ccb6691b2d93665ad20e5c9b2d91cb9365b21b36366c35b16cd60d9b1b361ad2da40d9b1b46cd8d9ce066cd8d68d9b1b3609b363669b3439366b1b34d9b0686d36367386cd8335a6c6cd8d9b04d66d1ce3639c6c1b31b34d68d9b1ce39c0d0399ad361738d69b09b8d9b0ce71acd846cd9c2e66cd84e5b361ad2d91cb9365b206cd36366c6cd83366c6b46cd8d9b04d9b1b3366869b358d9a6cd0c366c6cd8d9b066b4d8d9b1b3609acd8d9b1b360d359b1b36366c180
  decide +kernel

theorem part_lrrrlrrrrllrlrrrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b366c2e66b4d84d9b36173366c2367385b36709b39c2d9b384366c6cd8d9b05b3636366c6cd826cd8d9b1b360b66c6c6cd8d9b046ce366c6b60b66c6cd8d9b04d9c6cd8d9b05b36366c6cd820e66cd85ce366c6c273366c2e66b4d846cd9c2d9b361366ce16cd9c21b34d8d9b1b360b66c6b46cd8d9b04d69b1b36366c16cd8d8d9b1b3608d9c6cd8d9b05acd8d9b1b3609b38d9b1b360b66c6cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrllrlrrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrrllrlrrrrl part_lrrrlrrrrllrlrrrrr

theorem part_lrrrlrrrrllrlrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrrllrlrrrl part_lrrrlrrrrllrlrrrr

theorem part_lrrrlrrrrllrlrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrrllrlrrl part_lrrrlrrrrllrlrrr

theorem part_lrrrlrrrrllrlr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrrllrlrl part_lrrrlrrrrllrlrr

theorem part_lrrrlrrrrllrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrrllrll part_lrrrlrrrrllrlr

theorem part_lrrrlrrrrllrrll : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cd8d8
  decide +kernel

theorem part_lrrrlrrrrllrrlrll : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b98d9b383a6d839d1c3b31d3661b336c366c6c1ccdb0d9c6c35b31b366c03569b2ae546ad4d9b16ca86cd5a366ad40e66d86ce361b366399b3606b98d9b383a6d81d366c3b1b383b361d366c0ecc74d87668ecc06b4d56a3569cab54365b483a6d8786c6ce366c6cc359b1ad9b0366ce1ccd9b1b035b31b359b07635cc06ab539c6c5b3623655ca9ce39c2e71b10d672ad46ad3655ca81b366366b360ec6e60e9b61b83a6cd8798d9b06ce366c6cd83669b1b36366c06ce366c6cc3666c6b66c0d9b3873366c6c03569b2ae546ad4d9c56ca86cd5a366ab500
  decide +kernel

theorem part_lrrrlrrrrllrrlrlrl : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad98d9acd839d83a7618d9b1b31b386cd8d9b0e66c1b38d9b1b360d99b1b36366c06ce366c6cc3666c6cd8d9b035b3873366c6c039c7385b329b635b0db1b60b6c6d86cd846cd8e70b9c6e1366c6cd86d8db05b636c369b6086ab5366d1b16cca3956a9b4db0e6c2d9b1b103671b363586cd8d9b1b3606b670d9acd81ad98d9b360e9e6074e71ce0db31b8d83b3639c1d39c6e039b361d8d9b06ce366c6cd83666c6cd8d9b0072ad5366c736173636236656ca9b4db0d9b0b66c73610d69cab546ad4d995ca80
  decide +kernel

theorem part_lrrrlrrrrllrrlrlrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd66c3671b0d6cc6cd9b035cc6cd9c1cec0e9b8d8798d9b079c6e0e6e360766c3a6ce0d99b36361b363603655aa6db0d8b66c46ccad9536c6d86c5b68d886b568b59cae510ecd874d98738d9a6c3671b07336c3671b0d731b36701e639c6c35b386e360db3639c1d39c6c0e9b361e6366c1e71b0db3601ace56a2d5a6ccb65136c5b5a20
  decide +kernel

theorem part_lrrrlrrrrllrrlrlr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrrlrrrrllrrlrlrl part_lrrrlrrrrllrrlrlrr

theorem part_lrrrlrrrrllrrlrl : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrlrrrrllrrlrll part_lrrrlrrrrllrrlrlr

theorem part_lrrrlrrrrllrrlrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6e3335cc6cd9b06d36c1cdb0dc0d9ac6cd5a1ad8d9b036c6b9873a1b8c6ce3636c6c366ce1b335a6c0d9b31ccdb06d8d7301b36366c36c6b603696d89cb691cba4d721b3670b66cd84d7319b36708db16b6626d8b73106d8b66cc4da5b623696d89cb690e66b3616ce366c6cc26cd9c3399acd846cd98b66cd84dcc5b367080
  decide +kernel

theorem part_lrrrlrrrrllrrlrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b4d730dc3718d9c6d61b363586cd9c399ad3606cd98e66cd836c6b980d66ad46b4d96a86cd8d9ad0366ce1ccd9b06d8d9cc1b636730e741b663b1b0ecd87660d9c6c6d8d61b366c399ad3601b35a366ad435b1b36037199b3670e66ccd83b1ae60db1b61ba06ad3665b2356a6b62d990d9ab46cd56a06d8d730dc3718d9c6cd8d986b3635b3606cd9c399b33606cd9c399b3360db1ae60366ad1acd96a1b36366b00
  decide +kernel

theorem part_lrrrlrrrrllrrlrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrrrllrrlrrl part_lrrrlrrrrllrrlrrr

theorem part_lrrrlrrrrllrrlr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlrrrrllrrlrl part_lrrrlrrrrllrrlrr

theorem part_lrrrlrrrrllrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlrrrrllrrll part_lrrrlrrrrllrrlr

theorem part_lrrrlrrrrllrrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x736b4370
  decide +kernel

theorem part_lrrrlrrrrllrrrrll : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cda370e6399a6ce361ad366ce06b4da0d9ab46cd5a1b63835cc6cd9b06d3730736c3707363b1a3671b66c1b34d8d60e66c6e361b366399b33601b358d9ad0db1b6039c666b9399b360d69b3670369b06ad366972a3569aad990d9ad1b41b63730e7439c63671b36366c1b363635873366c6c3671b3636681b3670e66cd8d835cc6cd9c0366ab51ace55aa1b36366b00
  decide +kernel

theorem part_lrrrlrrrrllrrrrlr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad98d9b3360ec6e60e9b61b839b361e636686ce36cd8366c6c6b06ccd8d99b1b0d9b31ccd9b1b00d69b362d991ab5366c5b3621b3568d9ab503671b661ad363586cd9c399b363606b66366b360ec6b981d8e71b0d6ce1b360dce361d366c0e6cd876366c1d9b0db3601acd5a8d69aad4366b1b35a03b1ae61ba1b8c6cd8d9b1b360d9b1b1ad9b0399b36361b38d9b1b360366b3873366c6c1ad98d9b3806ce2d4e71ce1738d88d9b16cc9b3639c2e71ce10d672ad51ab4e71b172a06cd9c399b36360ec6b660ec6b986e8366c6cd873346b66c3667306cd36366c6cd8366c6cc6cd8d9b01b36366c6cd8366c6c6b66c0e66cd8d86ce366c6cd803569b362e546ad4e71b16cd886cd5a366ab500
  decide +kernel

theorem part_lrrrlrrrrllrrrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrllrrrrll part_lrrrlrrrrllrrrrlr

theorem part_lrrrlrrrrllrrrrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b935c8d69ad0db16b989b4b6c472da4e5d20e5b6272da46b935c86b98d9b360db1ae60e3696b989b4b6c40db1b1b361b3636cd8366c6c6c1b38db0d9b1b0e66b4d86ce366c6c06d8b7313699b62396d272e9072e936cd86c6cd836c6c6cd86cd8db360d69b1b037316cd9c26d8b5cc46d2db13696d880
  decide +kernel

theorem part_lrrrlrrrrllrrrrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b62d6cc4da5b62396d89cb690d9b361b38d86b98d9b381b61ae6366ce0da6d8368366cc6cd99b06d8d7306d1b62d9b313696d886ce3636c6b0d9b386ccd9b1b036c366ce1b336c1ae6366ce06d80db16d89b4cdb11cb6936cd86c6cd606cd9c2e66cd361366ce19b366c235cc5b36709b98cd73106d8b66ce136c66b988da5b6272db10e66cd3616ce366c6cd09b366c3399b363611b3670b99acd84d7319b367080
  decide +kernel

theorem part_lrrrlrrrrllrrrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrllrrrrrl part_lrrrlrrrrllrrrrrr

theorem part_lrrrlrrrrllrrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrrllrrrrl part_lrrrlrrrrllrrrrr

theorem part_lrrrlrrrrllrrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlrrrrllrrrl part_lrrrlrrrrllrrrr

theorem part_lrrrlrrrrllrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrrllrrl part_lrrrlrrrrllrrr

theorem part_lrrrlrrrrllr : start.l.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrrllrl part_lrrrlrrrrllrr

theorem part_lrrrlrrrrll : start.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrrlll part_lrrrlrrrrllr

theorem part_lrrrlrrrrlrllllll : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrlllllrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d69b42b66c6b4da14d99b3636616ccd9a6c28e66cd856cd9b0a6d98adb314366c6cd86cd8d9b05b36366c35a26cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9a366c6cd82d9b1b346b13669b1b36366c16cd36366c6cd820d9b1b4d856cd8da6c29b3366c6b0b666b36146b66c2b5b3614dcc56d8a1b36366c362d9b1b361ac4d9b1b361b36366c16cd8d9b0d6cd82366c6b1b16cd8d9a3626ccd8d9b1b360b666c6d9b040
  decide +kernel

theorem part_lrrrlrrrrlrlllllrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x738d9b0ae71b3614e71ad3616cd8d9b0a39c7385738d9c29ce366c2b9c6cd850d9b1b1b361b36366c6cd8369b1b66c05b3636366c366c6cd8d6c1b3636cd808e71b361b361ce39c39c6cd815ce39c2dc6c4e67385ccd9c226cd8d9b0d9b1b66c1ad36360b6c6c6cd86cd8dad8366c6c10
  decide +kernel

theorem part_lrrrlrrrrlrlllllr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrrlrlllllrl part_lrrrlrrrrlrlllllrr

theorem part_lrrrlrrrrlrlllll : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrlrrrrlrllllll part_lrrrlrrrrlrlllllr

theorem part_lrrrlrrrrlrllllrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrllllrrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b1ad82d9b1b36366c1366c6cd8d9b05b36366c6cd82366c6b635a15b3635a6b429b4d8d9b1b360ad9b1b36366c14366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d6c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820d9b1b3635a16cd8d9b1b3609b36366c6b60b66c6cd8d9b046cd8d69b42b66c6b4d685366c6cd8d6c15b3635a6b4286cd8d9b0d9b1b360d9b1b361b0d69ad1b36366c1b3635a366c6cd80b66c6b46cd8d9b06cd8d68d86b4d8d9b1b360d69b46cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrlrllllrrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x738da6c3671b0e66cd8738d9b02e71b361738d9b09ce3670b9c6cd844d69b1b1b5a361b36366c6cd835a6c6cd8d9b016cd8d8da6c6c366c6cd8d6c1b36366c6cd808d9c6c6d8d873366c39c6b3605ce366c3671b0e66ce1ce366c0a6d636366c366c6cd8d9b06b4d8d82d9b1b1b361b36366c6cd8366c6d9b010
  decide +kernel

theorem part_lrrrlrrrrlrllllrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrrlrllllrrl part_lrrrlrrrrlrllllrrr

theorem part_lrrrlrrrrlrllllr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrrlrllllrl part_lrrrlrrrrlrllllrr

theorem part_lrrrlrrrrlrllll : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrlrrrrlrlllll part_lrrrlrrrrlrllllr

theorem part_lrrrlrrrrlrlllrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad8ad6c53a574a35729ab50e71b16ce70a7336c2d9c6c46b98ad9ce14da56e62835b15ad8a74ae9472b94d5a86ce70e71b0d731b39c0ad7316cdc274ba44356a6b46b361ad9a6c2e66d84db316d988e5729cb506ad4d68d66c35b616cd89d98b6c46ad4d6a02
  decide +kernel

theorem part_lrrrlrrrrlrlllrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b362b67314d9ce15b39c28d9b15b3629ad8ad731439c6c6e361ccd9b0e71b3605ccd8b9c738539c6cd85ce36c20d9b16cd89b362d9b116cd8b66c4db16b6226e36366c399b361ce36c0b99ce1b8d86ce70d9ce050d9ce15b39c29b98adb1474ae94d5a86ce35b1ad0b66c6cd8d684d9b1b3635b05b36366c6cd823671ad3685b38d6c6b426b669b0b5b34d841ae70ad73853a574a3a574a6ad43671ad3616ce3626ce35a6b42d9c6b4d6847335a6c2e66cd8535acd85ad66c202
  decide +kernel

theorem part_lrrrlrrrrlrlllr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlrrrrlrlllrl part_lrrrlrrrrlrlllrr

theorem part_lrrrlrrrrlrlll : start.l.r.r.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrlrrrrlrllll part_lrrrlrrrrlrlllr

theorem part_lrrrlrrrrlrllrlll : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrllrllrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9a366c6c2d9b1b346cd8d9b04d9b1b1b363616cd8d8d9b1b3608d96c96ccd9b09cb64b96cd84366c6c9b36366c16cd8d8d9366c6cd86cd826cd8d92d9b1b24366c6b1b36366c16cd8d6366c6cd826cd36366c6cd82d99b1b36366c11b3366c6cd0b666cd8d9a1396cd36172d9a6c21b36366c366c6cd82d9b1b361ad1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d85b36366c35a26cd8d9a366c6c2d9b1b346cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrlrllrllrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce3670b9c6c4da6c6cd8d85b4d8d9b1ad823969ce36172e4e71b3608d9c69b6361b38d9366c6cd816cd2d9c6c90e71b1738d89b3635b1ad82d9b1b5b04738d8b9c7385366c6b635b05b3636b6086d8d8d9b0d9b1ad1b36366c1b3635b0d82d9b1b1b361ad8da366c6c35b1b46c10
  decide +kernel

theorem part_lrrrlrrrrlrllrllr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrrrlrllrllrl part_lrrrlrrrrlrllrllrr

theorem part_lrrrlrrrrlrllrll : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrlrrrrlrllrlll part_lrrrlrrrrlrllrllr

theorem part_lrrrlrrrrlrllrlrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrllrlrrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3635b0d9b1b360b66c6b61b36366c1366c6cd86cd8d9b05b36366c366c6cd8235b1ad86cd8d9b05b3635b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6c2d9b1b361b36366c1366c6cd86cd8d85b36366c366c6cd820d6c6d1b36366c16b635a366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046b4da366c6cd82d69b46cd8d9b04d9b1b346cd8d9b05b363668d9b1b36086cd8d9b0d9b1b360d9b1b361ad9b0366c6cd86cd8d9b06cd8d9b0d9b1b3602d9b1b361b36366c16cd8d9b0d6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrlrllrlrrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce36c6d0b66c6da1366c6cd8d9b05b4d8d9b1b3608e71b4d85b38da6c26cd8d9b1ad82d9b1b3635b0435b1b61b66c1ad8d6c361b3635b0d9b1b360d9b1b361b36366c05b4d8db0db1b46c35b1b46cd8d86cd8da366c6cd808d9c6d8da1b36361b38d6c6d0d9c6cd8d681738da6c2d9c6c4d9b1b3635b05b36366c6b6086b636c36366c366c6b46cd8d9b06cd8d9b0db3602db1b1b1b68d86b4d8d9b1b360d9b1b46cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrlrllrlrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrrlrllrlrrl part_lrrrlrrrrlrllrlrrr

theorem part_lrrrlrrrrlrllrlr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrrlrllrlrl part_lrrrlrrrrlrllrlrr

theorem part_lrrrlrrrrlrllrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrlrrrrlrllrll part_lrrrlrrrrlrllrlr

module

public import PeakReview.Proofs.MixZ14.Part0015

/-! Mixed root zero, proposed leaf ranks 13186663 through 13209139. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrlllrrrllrlrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb53968d69ad1ad35a1ad35a35a6b6036cc3569b336c6399cc3699d8c733606d9b035ad38d661c755a8e8359a6b638d663a7474e07586b3a674e1cc6e38c36b41d4ba7035a6b46b4d6874d6c35b1ad81ccd9c3a7474db01b36366c1b33998d9b30d666ccc6cce660d69b346cd366c0d9d3873606b635a35b1d0d69ad1ad368369b0d95b29b2b651ad35a06b635a35b1d0d6c6b61ad8ec0da6c6d361d36c369b6035a6c6cd836699b36346ccec61b34cd6c6c399b06cd8d9b0d9b1b3606b4e8d69d0d9b035a669ad363661ad86cad4d95b28d69ad00d69cb7139788e96d89e40d9d8caec7146cd6a856dc5728eab429b332b66694d56a8d6a9b0ad9b1a574d629b2b651aad535a1472ae54d9c656cd8ca0
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4ce718dc5b3630d99b319b4d8d1b62d9b1c0d6a6cce661ccd3366636719b38c0
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd69ad0dad1d35ac0d9b8366c730d69ad1acd6359ac1b61b638359ac6b3586ace58d999b3306cd6b41cd8d86cae594d68da6c0d66b1acd61ab39639672c1ad6359cccd0d66cb1b2cd9b1a6a06cdb0f1cda06cd8f46e8366c1b2ce58d99a6ccd0d9c69a9b3391b38e4d9c836c6b4d6836b46b4d686e06cccd36668d9c69b334366c6c6a6ce391b36393a6b035a6b46cd8d9b035a6b46b4d687360d99a57364a6ab651aad53680
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad9b0d63b1c3b1c6c36cd1d8731ccc3b19d4e1d4e3a70738e70e66c0d9b1b1a6ce346cd8d366c686cd8d9c3668d9b1cc366c731d3701ccccd9b1cc68d9b1cc69acd8d9b0e6683666c69ad366c36686b366c35a356cd1acd9c00d69ac6b4d61d35a35a6b41b8d69ad0dd1d35a03a9d1b1a9cccd1b36366c3668d9b1ce0d9b46ce1d3c0d66cd86b367074db074ec3606b34d6635a6b46ad8d6c039c666b31acd8d9b0e668d9b1ae0d6c6e1d38356cd1ab661d3b074ec381accd4d69ad1ad35a06ce9e15ca366ab540
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b3366366730d99cc66d8c7633a60d6b31b4cdcc61b4cdcc63b319d9a380d5a6b3586ccce6636666ccc1ad359ccd30d673331ccd3366c731a039b1bd06d8dc0d7319e31d8cd1b668e3a70e7186b33998e719ccc3671cc66cd8c6d3634d6c681b35a6b0e6e80f319d8c6b1d4e398d86ce363366c6366c66cd8c366c6ce1b1b36361b363636c6c06cd698d9ad35a06ab5367195ad8d28d6a6b540
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lllllrlllrrrllrlrlrrrlrrl part_lllllrlllrrrllrlrlrrrlrrr

theorem part_lllllrlllrrrllrlrlrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrlllrrrllrlrlrrrlrl part_lllllrlllrrrllrlrlrrrlrr

theorem part_lllllrlllrrrllrlrlrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lllllrlllrrrllrlrlrrrll part_lllllrlllrrrllrlrlrrrlr

theorem part_lllllrlllrrrllrlrlrrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4e8e5b2790e9e91e93d20d69ad1ab5365b306b4d6b30d6a72e66980
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8e7a0d9b0d9c639b51b1b30d9ad35a1b61b361ad536367036a6b4d686d68e9ad606cd86cd8e61ad35a35a6cd836c371b06b4d68d6c6b4366c36c6c355b29ad1b4d80dc6c731a9e8dad0e7a0d9c399874e8e9ad837474e839e1b83671cc35a6cd1acd8d66b06b4d9ab0d6b1ace66607363c6da06d8dc366c07a36b439c366c36668e9ad61ad6359b2c1b5a3a6b581cf0dc1b8d8e60d69ad86b58d6b074e8e9ad81e36c39e06e3636706acd6359ac3659b2c72cd960d6ac6b33671a686b36663599b363635035b1b361cdb0e6b60366d687a3a6b41b3600
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d35a35a6b90e9d1d383a6b61ad8d6b074e8e9d035b30da66b670c74cecd870798cecd1c399d4e81ae98d74c399cc6b981acd998d999b36398d0d666ce36346ccd8cd9b1b386cd035ac6b399986b36663599acd8d01e8e9d0d8e6e86e035a6c6cc73346b635b30d6cc6b983a6b4763a06d98733634d998d6c6c6cc399b19b36386ccec61acd98d8d6c6c3a67381accd9b1b31c3699ab66c3683699ad9a35a1d33ad1e600d69a74cd69d0e9d1d3a00
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce9d0dc37474e873740da35a6b661ad698e5b98c1d35a35a6b981ad35ac35ac6b399a60e9ad1ad35ab01b38d9c0e9d1d35a1ba3a7074d68d69ad83a7474e81ae61ae6358e6731b0d726b986ba63683666cc6cd986b4cd9c63666e306b598d9b398c36733631b33671b361c0369b1b637a00
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lllllrlllrrrllrlrlrrrrrrll part_lllllrlllrrrllrlrlrrrrrrlr

theorem part_lllllrlllrrrllrlrlrrrrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d335a6b43a746b4d68366b4d6874e8e9ad80e66ce0d69ad1b4ce718e5cc1ad35a359ac6b3581b360d69d1ad3586b4d68d69ad06d86ab54d56ca366c0d726b46ccd98d6c1ae4d730d6d31ae981ad8d68d9ac6b60d6c6b661ad58d9ad301b3636c6e06ce6335b18f19d8c36cd871d8e1d3360d999ccc73336661b38d34d9c68d9c66ce340d9ad31b3606b4d3598d9b1ad86cd98d6c0db4356a6ccae651acd680
  decide +kernel

theorem part_lllllrlllrrrllrlrlrrrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrlrrrrrrl part_lllllrlllrrrllrlrlrrrrrrr

theorem part_lllllrlllrrrllrlrlrrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrlrrrrrl part_lllllrlllrrrllrlrlrrrrrr

theorem part_lllllrlllrrrllrlrlrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrlrrrrl part_lllllrlllrrrllrlrlrrrrr

theorem part_lllllrlllrrrllrlrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrlrrrl part_lllllrlllrrrllrlrlrrrr

theorem part_lllllrlllrrrllrlrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lllllrlllrrrllrlrlrrl part_lllllrlllrrrllrlrlrrr

theorem part_lllllrlllrrrllrlrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lllllrlllrrrllrlrlrl part_lllllrlllrrrllrlrlrr

theorem part_lllllrlllrrrllrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_lllllrlllrrrllrlrll part_lllllrlllrrrllrlrlr

theorem part_lllllrlllrrrllrlrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b34b9c73858d9a66cc9ab646b36636c86b5a636b0dac706cb64d699b38c35a69b3631ad3366c6c0db26d586d58dab01b34dc43955ab366c68db30dace1d436b1c723690e556b4d4d9cc6c356b360dac6d6836b1c68d9a476a550
  decide +kernel

theorem part_lllllrlllrrrllrlrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x738b93b1748d6969ab0dcc6d9c1b5a6b436b4d6071d68eb43ad1d6830d969ad1b2d9365c8738b64d9723666c9b2d906b4d96a366c67389b363366c60d96a6ce2e646cd8cd9b18d9b1b1b363406e37036cd8758758e19cb49ce2d9365c8d96c9b2d90d9b19b3631b33646b38dc636cc0db036cd36687661e63a1ad475a3a349cd8f1e0e6367386c366c6c73630d9c6cc6c6ce6361ab3635a6c0d99b8c6cd8738e70d86b36366c6c1acd8e669b0d66b4d80d6c6cd81d2ad3666cc56ad698a6b40
  decide +kernel

theorem part_lllllrlllrrrllrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lllllrlllrrrllrlrrll part_lllllrlllrrrllrlrrlr

theorem part_lllllrlllrrrllrlrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ae6537586e8669b356729b334f1c683a72b39660f51e83c71835a72b4dad15ca0
  decide +kernel

theorem part_lllllrlllrrrllrlrrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cb33966359ad1cacd8ec71c9ca738e70d06d9cac1b5cac3741b5ad0f0f11ad358ec71c9ca738e70d1b34d4dc73860dcb3395835cb339586d6836b4d687476380
  decide +kernel

theorem part_lllllrlllrrrllrlrrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x738cd39c738723b1c726a738e70d60d6ad1e38b4e7198db346d61ce1e38c6d8dacd83c6da839c73806b4dc6669b5a6b43c39c39606d738cd0dd607356acd436b439c1b5a39669b36c39e0e71e0e787386cc0d66b4738ccd636c6d878f0738e61e3c39c366039b9c6672c1b4d5ce334e71c6036d686dad078dd406b363668d9b1b38738e46cd8d9b439c7381b36371b80d69b4e8e9c399a35a6a0d69b38e6399366c6b06e566ac0d9cacd6359a1b5a1b5a3835a6b46b6366d0e71ce0db1ce1b8d839e1ce06b4d68da6d1b4ec1ce39c1ce8e70d9a1cdc366c36c6c06b35a39b47386e31ce370e46cdc367839b1b035a6b47638e4e539c73868e71c9a9b8e70c06d69ad0dad35a0dab5a1b5a6b400
  decide +kernel

theorem part_lllllrlllrrrllrlrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrlllrrrllrlrrrlrl part_lllllrlllrrrllrlrrrlrr

theorem part_lllllrlllrrrllrlrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.l (by decide +kernel) part_lllllrlllrrrllrlrrrll part_lllllrlllrrrllrlrrrlr

theorem part_lllllrlllrrrllrlrrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72b4e5728eb1ae9d615e8a15bac29cace5635b1b3856d9b0a6cad942b5a72b94e572850
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b39969ce330d59ac74d3a6c3670dc6e1c8e675361b37606cdd0e700d738b46b3ad1ad9b07536b41ba386eb43743903a6e65a1bac0da9abc719a738cd074de38b41ba3839c7273273c39c39c61b3639c39c68d6c7361ce39c06b35a366c359b46cd8366ad1acd66b06cd9a367366035a6d1ad8da1b635b0db1b3601b68f0e639c6369c738738e4366c6c6ce346b36366c1ae3663a6cd81ad8d9b1b0d69b34d836b1b5b01b36366c359b1b3601ab39c66a369b47386d38e61b36366c366c7380d6ac6e2b94d95b281acd3996738cc366d1ce1ce346cda39b839c6e06cd8da366c6c36c6b61b636c0359cac735a6c36b60f1c371c72359b1b386d38e700e9ce334e71c721b59cad00
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6e38e4e64dacd6686d6c1ce1b8e390
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.l.r (by decide +kernel) part_lllllrlllrrrllrlrrrrlrl part_lllllrlllrrrllrlrrrrlrr

theorem part_lllllrlllrrrllrlrrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.l (by decide +kernel) part_lllllrlllrrrllrlrrrrll part_lllllrlllrrrllrlrrrrlr

theorem part_lllllrlllrrrllrlrrrrrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b36369c369c730d9b46d4db21b4e8e9d80d9b478db80d9b1acd86b4d68d69ad06cd8d69b2d4359ab46cb64d9b19ce2073639b6036c9d1d4e1d8e391b4d9a1ad35a365c9cb90e65b26cb646b364db20d9b6036b4c761d8e1d8e391b339c39c721b363399365b23666cc6b3660d9b1a6cd8c6b3661ad3670db30366b1b34d9b01cacd58d96c95b6629ab503966738e70c6acd9cc61b2d4d68d5c9b90d9b26d46d4e0d69ab646b364d9b36306d4db30dacc6d6680da6cd8736c366b601cacd58d9b38c6d986d98ec1b59b0e3986cd63671c81cace56366cd8d1b6706d9b0f06d5a38e61b363670d9c73035a762b5395a80
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrllrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cace66639669ce39c30da9ab59b06e86e8c6e38d1cda8e74371b839c7306b4d68d9a731b360d69acd8369acda1b6c0e6b4d9b06d686da38356b1b3639c1ad3669b3606cd9a6cd8366b4d66c06d6b436d6836d61b6a00d672b1b8e34e5366cd359b06d6c1b6c386dac38e40d9cac72b4d9acd66c1bb06e8e1ba38e41d35cac0
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrllrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e38b536b35a1e1ce1ce390eb1d66c1d3b0731ceb0f0c6ad3598d9a78d8366c73706cd8359b351b35370366ac6b4d9b074d9b03669b361acd636c7381ad366cd074d6b437403672b1cad3a6cd856e8a0
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrllrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6a38e4e536b4d6875a1da387638e4356b361ab9a73074eb074ec387536cd0dd0dd11b353c68d9b0d9b1cc359b1b6360d59b346cd361b6366c0d9a6cd86cd3c6366c1ad8d66d06b4d673437600
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrllrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7359acd837437470db1c7236d9a1b6b06ea3741e3c39c0d9b3639c1b66c1b66c386d68e391cd9a6c36b4d9a0dad35a1b5a6b40db1d8763c03566c6cd4dc7306d36366c1b3568d9b606b5635cd83a7606b3566c3669b34e683b1ad60e9d587a06b4e66c366738359cccd86adc6c0dacd86b9b1b06d9a35ad4d80dad1ad9b06d636b3607536cd0e6d9a01b8dc363998db1b1b30d9ac6c6ce1acd8d9c0d9a6e346cd86cd8e61ab3636c6c1ab3639a6c35a6cd80d9b1b1a9cdc370e70e71a1b8e6c39a366c366c6c359a9cd31b8e706d8dc36701ccd8e63671a359b1b361b8d8e70366c73361ce36366c1b34d66c35a6cc6e37000
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrllrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrllrrrl part_lllllrlllrrrllrlrrrrrllrrrr

theorem part_lllllrlllrrrllrlrrrrrllrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrllrrl part_lllllrlllrrrllrlrrrrrllrrr

theorem part_lllllrlllrrrllrlrrrrrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrllrl part_lllllrlllrrrllrlrrrrrllrr

theorem part_lllllrlllrrrllrlrrrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_lllllrlllrrrllrlrrrrrlll part_lllllrlllrrrllrlrrrrrllr

theorem part_lllllrlllrrrllrlrrrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b366c6b35836b60dad870db1c72366acd6366c1b66c1b66c386d8e390
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lllllrlllrrrllrlrrrrrll part_lllllrlllrrrllrlrrrrrlr

theorem part_lllllrlllrrrllrlrrrrrrllll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x738e70e71cc371ce1b3439b8738369b361ad8d9ac1b35b0da6cd81b8d839c7386cd1ce39c346d8d8db186cd68d69b2d90d66b46b4db20d9b1acd5a1b368da6d903c6d878dc039c73872738f0d1b39c358d9b861b35a366cd4366d1b36b0366b1b3686cda366d039b61cdb06d8e6d01cb339c738639666e39c30d666c9ab647364db21b66636a36b1c1ab5366ccc366ccc6cd9b1b036c9b5986d636b406cd635a6cc369b361b6366c00
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrlllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd9b0d6c6cd8366cd86d366c0dc6c39b61b366c1b68e6b606cd8366c6b4d686cda369b506b6359b4366c6d3681cf0e781b6366b4366c6b3568369b361ad8d9ad0371b80d9ad1b36a1b368e781b368d9b4366d1ce0736c366b60db4736c06cd6366b4366b46cd66835b1b3586cd8d9ad036c6da1e36c06b64dc8da9c36b1c730da9b646d6636b4d81b4ec3c780d9b1ace61b366c371ce0365a6b46cb9365c86cb64d972365b26ad906b4d96a3999b26cd8d366c60d5a7333646ccce66366c6c6cd8d01b6366c39b61b366c00
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lllllrlllrrrllrlrrrrrrllll part_lllllrlllrrrllrlrrrrrrlllr

theorem part_lllllrlllrrrllrlrrrrrrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd98d9a6ce0da6cd61ad8d9b40d9b8366c6cd986cd9b0da6cd81b360d9b1b386ce39c1b61acd9b0d9b1b360d8366c6ce1b3a39c1b4d6c1b36366c366c6cd8366d072b94d68d95b29b40d9c73873346cd8d9d0e71ce06cd8f1b606cd366c366c6cd835b1b35a1b36366b40db1cf01d38e4e5366a359b1acd86b4da369d06cd81ce3353669a8d9ac6cd86cda39c1ad366c0d9b1b4ae94d680
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lllllrlllrrrllrlrrrrrrlll part_lllllrlllrrrllrlrrrrrrllr

theorem part_lllllrlllrrrllrlrrrrrrlrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b8cce58e78738738c738e70e4399ce873707370e1b36370dc46b3999a8d66d8d68366cd986d39ad80d9b2c6cd9b06ce68d9b8039c6e1a738cc738e70d98e71ce1a1d636cd83ac6ad66c0e751ceb40dd1ba1cf039d873ac1e370738f03669b1b3346b4d98dc6c7306b4d68d9b1b3835a6b46b4e6366c06cd9a6c366cd366c0e6b4d9b06d69b3406b4cd6359b1b38d0dac6ccd86b53669b380dac6d5b06db0db5a003572cd46e2cd6399cd6c1b8dd606cdd839e06ce6c366e839e1b806b4e56738cc39969b8b1b58d9a6cd839b36683761e836d686e8730e6d9c1b359ccd81bac39b59a06ea3750e7800
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrlrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x738cd358db1b6c1cf073c39c1b36d0e70e71e0399ce1cdc1cdc3706cd8e70e7186b3671b1b0d666b4e635a0d666b4d8d687336b1b360366b31acdb1a1acda68e673600f1c5a9ce3346d6cd0dad839c3c71a36d686d66b41e3741e3c39c0753b383a768398e751ba18e7474ecd078dc1e370dc0d69cd1b361b38e61acd4d8d9b06b6366c3b1b3606ad366c366c6cd8359ac6cd360e9ad86ec06cd8d9b0d68e71c9b31ce361b8d8d9c0d5b361cce61ad3669ce3435a6c6cdc0356cd8733986b4d9b0e69b1b3607535b3836b46b3669cd000
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrlrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x736ccd839acd999ac0dd61bad03746da1cf0376686db341b8dd41e370e70366cd8c6cd9b1b06cd9b1cc366b36366c06d69b0dacd836d61b681b3998d9b3630e6b4d86d9a6cc0dac6d86d8db00d9a6cd86d1cccd639b86e0d9c6ce06da6c35cc356cd4e71a1b3366e01b9a6c36730d5cd33586cd371b03ac6d9b07668d6cd39806b98cd66cd86b43ac71b59b0db380ecd1b46d9a35b381cec3a7668073334d9b1a6a371b1b1b31cd8e6e0d9b0d9b1b0366c66a738dc363671a1cd398d9c3671b0d9a73631b361b370d9c0356733346ce34d371b1cc733073334d9b1b1ac366c6c6cc6b36366c366c6c00
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrlrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ba36d9a0f1b83c78738371bb073c1cf0e0d66cd91b4e6cd06d36cc39b681b35a8da73660d9b473700d9ad31ccdcc61ccdcc6c399ce06b6636730d9d31b3606b58d9b330d66ccc6b36669b035b1ad986b58d9b3300
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrlrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrrlrlrrl part_lllllrlllrrrllrlrrrrrrlrlrrr

theorem part_lllllrlllrrrllrlrrrrrrlrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrrlrlrl part_lllllrlllrrrllrlrrrrrrlrlrr

theorem part_lllllrlllrrrllrlrrrrrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lllllrlllrrrllrlrrrrrrlrll part_lllllrlllrrrllrlrrrrrrlrlr

theorem part_lllllrlllrrrllrlrrrrrrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x738b4e719a36c71c9cc9e36c39e0e71c0dad1b347535b06e386ec3760e474d8eb46b98371ceb0371bac1cf01b3358d99b30d69cd8369b31acd986d36b03599b3634e661acd8d69cc6ce3606cd36c6cd8d839ac73669cc00e719a7638e4e51b59a359b4d83a6b583747839d9a1ba1c8d9b1cc6cd8d86cd8d9b06b6369b0db3606d366c6cc36b360dacd87a00d6ac732d39ac73586cf06d8f439074d66db0af140
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b59cc36b60f1c3c787236d87356cd81b8dd6078dc39c0d9a6ae46d368736636cc39c1ad359ccc39a9cd9b1b036a6d6986d8db600d9a66cd8c6ccf186b398d8d6d1cc3a67381b339c731b0da66b66c35a0da66b66c366874d3b346b9806b358d66b0d59b2d1acd60d9b2c6b3671a6c1acd9c66a3599b36363668039ad35a6e306d9ab07a386dad0f43986b4d9b18db30db361d60dad361d68768e06b4da36c6e0e6730d6a7361b360dad1cd8758db035a6cd4dc7306cd8d9b06cd66a35a6d81d636c3a760366c66a6ccd1b38e6366721b363639c68da71b30d9a6c6ce1b363670039c5a6d8dc39c39c61d33a70e6371e18d999b3346b3986ccd8d71b0e66c06b3c5728de15ca6ce362b6c6ce140
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrrlrrl part_lllllrlllrrrllrlrrrrrrlrrr

theorem part_lllllrlllrrrllrlrrrrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrrlrl part_lllllrlllrrrllrlrrrrrrlrr

theorem part_lllllrlllrrrllrlrrrrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lllllrlllrrrllrlrrrrrrll part_lllllrlllrrrllrlrrrrrrlr

theorem part_lllllrlllrrrllrlrrrrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7359a9ccb4e71c6836ace560f470db5a1e873839ad39c719ce3306cd66b1ccd3366606dad0dad6681b68db583c6e0367334d4e71ce1a367306e566c1b566ac3ad06d69ad0eb43d1c1b371ce19b8e631cce60d9ccd336698e6730366cb39636699acc1b359ac6b36036b4d686d6686dac36b00
  decide +kernel

theorem part_lllllrlllrrrllrlrrrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrrl part_lllllrlllrrrllrlrrrrrrr

theorem part_lllllrlllrrrllrlrrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrrrrrl part_lllllrlllrrrllrlrrrrrr

theorem part_lllllrlllrrrllrlrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrrrrl part_lllllrlllrrrllrlrrrrr

theorem part_lllllrlllrrrllrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lllllrlllrrrllrlrrrl part_lllllrlllrrrllrlrrrr

theorem part_lllllrlllrrrllrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lllllrlllrrrllrlrrl part_lllllrlllrrrllrlrrr

theorem part_lllllrlllrrrllrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrlllrrrllrlrl part_lllllrlllrrrllrlrr

theorem part_lllllrlllrrrllrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrlllrrrllrll part_lllllrlllrrrllrlr

theorem part_lllllrlllrrrllrrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74b539728d5a9cb4d5a0e3ab513caa71369a6a6ce339c4d99d8c3699b26b36981b64d4dce19cc8e716c9b36363e1c61b3634e718d66e31cc6e637383601b63b81d8bac63c5b6e8630d86cf0ce4e64d99b31b1b5a36dc0e61ab359ac1aad39c72d1b0dab340db360d6b4e8d6c31a754e26b506ce339936c66c8db19b26ccd98366731cc6d8dc361ab34d9b34706b34d9b1c36b340d9b360d5a9ace58733336668d99a6ccd06e0d99b315b59a29ad472ab69c6c53680
  decide +kernel

theorem part_lllllrlllrrrllrrllrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b58d6ac2b7453c5672b51b2ad94d6ca15b4d6ac28dc55ca9d53a2ad6ab1b450
  decide +kernel

theorem part_lllllrlllrrrllrrllrllrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad3535a635a74e1d3a740e8d66b4d66863566cd661c6d58e0d5ab347474c74b4371b1cc66b4e9ad0dc346d8d8d35aa6d1cc1d38d4e9d18db1bd03668d6699d3a359a1ae0d6666ce61b1ad6380
  decide +kernel

theorem part_lllllrlllrrrllrrllrllrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738b53667236669ad0d9acd1b586d6383659accd91accd4d69b1b38d06d36d0db46da80db1ad8d9c1cdb0db1b3680d69ad1ab358d66c1d35ab0d6ac6acd5a681b637a035a6c6ce346b4d9c1ad3670f06da8e391b363670da9c7306ace58e59b30d5b1a74e1ccd8366b535b00d69b1b38d1b4d9c1b4d9c3706da38e46cd8d9c369c74e06ace58d66b0d699b31b3360d9ad35a06e2b395a8d995b29ad50371c726a738e70c738e4d39c73861b4d363670d99a366c6cdc1b360d69ad1b38e474d6b0dc738072b3958dc71c9a9ad363670e581cace56371c726a6b363670d9435a6b9580
  decide +kernel

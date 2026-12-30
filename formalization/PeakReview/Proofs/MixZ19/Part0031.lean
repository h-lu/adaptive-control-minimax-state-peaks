module

public import PeakReview.Proofs.MixZ19.Part0030

/-! Mixed root zero, proposed leaf ranks 18102298 through 18124245. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrrrlrrllrlrrrrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x771b0eb48e71b86cd8d9b0d9b06ce3666c0f38e7075a61cda39c366c6cd86cd8366d1b36336700ed25b38e5b0ece0766339c6b46b66c1adcc039c7386cd86e36366c1b36366c366c35ac6cc6cd81b66c366c399b4da1b66c0738e70dc6c39c7386e360d9b1ce1ce361b3639c3671b0366cd86e3706cd8d69ad0d9b3601ccd8d9c365b30d9a6c6cd86d363670366c66d9b0ec0e71b1b386e363661ce366c366c371b61b3606d9b0d9b0d9b4da1b66c00
  decide +kernel

theorem part_lllrrrrrlrrllrlrrrrrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6c6c371b0db361ce360d99b3636c1b8d86ccd9b0d71b036cd8d9b0738dc1b6c6e0e71b81b3366c6cd839b1b83666cd8e6c1cd8d700d9b61b86cd87363636706cd8db0d9b0d9b1b61b360738e6d0d9b0e71ce1b360d9e1b3986cd86ce366ce0d9b00d9c6b4d686b66c1b36366c70d9b1ad35a06cd8d9b1ad8399b360e71b86cd8e1b3635a6b406cd69ad0db360d9b1b36361ce35a6d03666b4d686cd9b06cd8d9b1b0d9b1ad35a00
  decide +kernel

theorem part_lllrrrrrlrrllrlrrrrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73a35a35b360d6d9b0369ad86cda1b3366c359b306ce71b81b36370d9b46cd86cd80e9d1ad1adc6c1cb6cd81b36366c35b1b360d9b1b361b36366c0d9c7368e70366b1ce1ad8d9b0da6b60e71b8035d9b0771b81b36368d9b1c36cd8366c6d8cd9b01aecd83d9b0369ad86b46ccd9b0dc1b39c6c1ce370d9b19b3600
  decide +kernel

theorem part_lllrrrrrlrrllrlrrrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lllrrrrrlrrllrlrrrrrrl part_lllrrrrrlrrllrlrrrrrrr

theorem part_lllrrrrrlrrllrlrrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lllrrrrrlrrllrlrrrrrl part_lllrrrrrlrrllrlrrrrrr

theorem part_lllrrrrrlrrllrlrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lllrrrrrlrrllrlrrrrl part_lllrrrrrlrrllrlrrrrr

theorem part_lllrrrrrlrrllrlrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lllrrrrrlrrllrlrrrl part_lllrrrrrlrrllrlrrrr

theorem part_lllrrrrrlrrllrlrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lllrrrrrlrrllrlrrl part_lllrrrrrlrrllrlrrr

theorem part_lllrrrrrlrrllrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lllrrrrrlrrllrlrl part_lllrrrrrlrrllrlrr

theorem part_lllrrrrrlrrllrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lllrrrrrlrrllrll part_lllrrrrrlrrllrlr

theorem part_lllrrrrrlrrllrrllll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74f18e3666c6cd8d9b0d69b06d8d8da6cd86b4d9b01d63a369a767036761b363980e5d8d98e668d746cd39835763661b334d740369d1b36366396c1b66368d9b3361ada06cd69c399b334d81b36366c3666c73360d9b1b361acd8d99b03669ad35a1b4d8d9b1ad01b366c36cd8366d26b90d9b361b66c1b36364e71a836cd8766c1ce366c4d9b21ad9b0db360d9b1b4c6cd01ada743a66d98d83a6e9835b1b386b4c6cce63366c6c1b36366c3666cc6cd836719b636701b33b30d9b1c6b4c366c731b36366c35a6c00
  decide +kernel

theorem part_lllrrrrrlrrllrrlllr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x739c6c6cd86cd8e39a6e03ca6cd8ce71b0d9b1b1b363037199dc6c3cc1d8d98eb4e68766c0357670dc61b38cecd87660794db38d03a69d38f3076335a6cd873606e9c8e57670e81b38d8d8e669c399a66ccc366c6cd86ce36706cd8e63671b06cb6c0d9a66b986cccd646ce63635a63671b1b1ccd3807a6374c3750d699e61acb51ad8d8e98e66c6c6cd30763663570ece1e61b3335900
  decide +kernel

theorem part_lllrrrrrlrrllrrlll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_lllrrrrrlrrllrrllll part_lllrrrrrlrrllrrlllr

theorem part_lllrrrrrlrrllrrllrll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b666c36b60d5b363986b3671b036cd8d9c1b99cc1acd9b1b360d66cd8d9b00d9c6c72d1b363663671b07668ec35b3361b6680d99acd86ccd69b06cce663666cc1b38d9b0d99b30d9b3873366036666ce70d9b06cd8b64d9ad16cd886cd8cd9ce1b360d9b16ce26cd62d9b106cb9c6e1b360d9b1c6b6386b4d68cd9b10d99ce39c366c1b3638d9c35a6b45b3620371b1ad98db076c36cc35b38d86d9b01cce669b0d69d1d39399a06cd8d9b0d669ccd8366c6cd86ccd66c0d69b1acd61ad35a3666b406b66c6c365a6b4b6435b370d86cb4e716c836cd8c6b4d8d98d9b16b621ad9b1b0d6c6c6d2d900
  decide +kernel

theorem part_lllrrrrrlrrllrrllrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x738e69ad0e9c75a3c0d9c6c371acd686cd6b06cd8d836c6d986cd8d9b60d9b606b636cc366c6cda1b36c06e63ad8366b4d9b06da6c0db1d87335b360d6d80371c6e386d1b636c36c6d836c1da35b0dcc766c0ec6c6b68db3603b361b361b5b18ecd81da368dcc766c00
  decide +kernel

theorem part_lllrrrrrlrrllrrllrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.l (by decide +kernel) part_lllrrrrrlrrllrrllrll part_lllrrrrrlrrllrrllrlr

theorem part_lllrrrrrlrrllrrllrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3636c35a6cd86d360d66b61b366c1acd9b1cc369ccd80ec746cd8d9c365cc1cb63b0d9b1b361b38d980d9b1b1b36361ce339c61b3635a366c6cd8366c6c6cd8d81ccd3668d99b30d99cc6cd86ce33671b00d6c9b8b66c365c86b9c6365b361b8b641b64d9b16cd686e2d90d7331ad8b66b0e6c5b203b19ccd98f306d34d9b1b606ba63a69ad8e81b3363668d99b30d99b31ccd86cd8d8d99b03566b46b4d68d99ac06e70d9b0da70db361b361b39360ecd86cd86d93a1b66c366c36c9d00
  decide +kernel

theorem part_lllrrrrrlrrllrrllrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ada743a66d98d83b1ba60d66cc6cd1ad8d86cd8d9b0d9b0d9c6cd86cd81b36359b30d9a6cd86cd8d9b03666d9b0d9b01ad8e3b360d99b386cd86ce636835b1b1ad31b3366366c366c6cc03a9d871d38ecd8399b31b46b63835b19d26ce6366c366c6c0ecc6cc6b638ecd81d9b0d9b0d6c67480
  decide +kernel

theorem part_lllrrrrrlrrllrrllrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.r (by decide +kernel) part_lllrrrrrlrrllrrllrrl part_lllrrrrrlrrllrrllrrr

theorem part_lllrrrrrlrrllrrllr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_lllrrrrrlrrllrrllrl part_lllrrrrrlrrllrrllrr

theorem part_lllrrrrrlrrllrrll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_lllrrrrrlrrllrrlll part_lllrrrrrlrrllrrllr

theorem part_lllrrrrrlrrllrrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab5a5adb8d87643a66b9c73836cd80f926b6cc6074f64c3835a572e4cecd8746d9b360dce39c079c6c3a373366c1b9c738074b738d8790e99db360ee3600d7cc3c86bd9b07a07a4fa300ee8a7f233d987a0f20e90
  decide +kernel

theorem part_lllrrrrrlrrllrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lllrrrrrlrrllrrll part_lllrrrrrlrrllrrlr

theorem part_lllrrrrrlrrllrrrllll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x766366c3b1b360d6cd8738d86b66c39c6c0ecd8d98766cc1ad9b1b360d6cd8d9b00e5a6d1b36366366c6cc1cd35c8f31b31e63660356b1ab661ab64d5b21ad35b0d69ad03666c6d8d9b06cd8d8db1b3606cce6cd0e666d3981ccd2e6693665b323665acc9cad990d999b331b3367186ccb598d65ac80d738d86b6c1b334d9b360e669ad9b01ab536669b33439c6c6cc6ce366c366cd807663a3671ad872d9b03d1d986b36cd8359ce39806cd8d68d9b1b360d9b1ad1ace6366c0da66d8da1b6336c6b40d9ac6ccd9a1b34d8d9b1b3606b35b0d99b34d80d9b361b366c1ad3686cd9b0d9b360d9a6ce41ad9b0db360d9a7390d9b361b66c1ad35a00
  decide +kernel

theorem part_lllrrrrrlrrllrrrlllr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74cecd87a0f19db30f603d386bc740d66b1cccd9986d8d9b0d9b361ad9b01ab58d5b330db31b361b366c35b3601ad9b0d6c356d986cdb3035a6b51b334db361b6600dd98e86bc7906b91ad35b0d9b1b35836666d9b0d9b0356b1ace5a1b363635b361b66c036c766c1b4d9b0d6c6cd81b63c35b61b366c00
  decide +kernel

theorem part_lllrrrrrlrrllrrrlll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_lllrrrrrlrrllrrrllll part_lllrrrrrlrrllrrrlllr

theorem part_lllrrrrrlrrllrrrllrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3635b0e5b360d9b1b361b66c1b36366c3ad80d99a6ccd1b3634d9b1b306cd8d9b0db361b66c03b361d9c1b3636663666b4da06b66c3b360d99a761b3635b00d9a6b86cd86cd35b0d9b06cd8d8d69b46c1b635a359b1b360d9b1b1b34d8e606cd8d8d9b1b38366c66cd8d83669b1b36366c1b3634d9b1b01d8f0d9d83671cf03b1d86d36e078e39d803b361e46cd8d9b1b0e5ad3606b66c3b30d99b1b66c1b38d9b01aecd87660ec99b2d9b0ecd806cd35b0d9b0d9a6b61b360d69b4731ad368e70366c6c730d6731b361ad398d6c6c1ad3668d9b0d69b346cd81ce6c3b1e0366c6ce1b361b8d8d9c61b4d8e633671b187336366c399b1b360d69b1b361ad368d9c0d6c71d8e00
  decide +kernel

theorem part_lllrrrrrlrrllrrrllrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6bb31d0e99ad9b0ecc0e9e98366b1b361b34d9b1b06cd8d9b0db0d9b1b361b606b4d6b0d99b1b34d9a0d9b1b31b366c36cd806b59b0eb4e60d99b346cd86cd8d9b1c0d6d1b586b4da35ac6cd803a7a61c6b35a6b43ad3670366c6cd86cd87336366c6c0d6c6cd86b5986ccd9b0db360d99b361b3603ce398766c1b38d69ad0d6b4d6c0766c3b360d9a6cd8d86ccd9b1a00
  decide +kernel

theorem part_lllrrrrrlrrllrrrllr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_lllrrrrrlrrllrrrllrl part_lllrrrrrlrrllrrrllrr

theorem part_lllrrrrrlrrllrrrll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_lllrrrrrlrrllrrrlll part_lllrrrrrlrrllrrrllr

theorem part_lllrrrrrlrrllrrrlrlll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x738e70d9b0db1b35a1cd9b036731b361cd6c36b6039c7386cd86ce35a6d0d9b360738e70d9b0d6c6b35a1b366c035a6c6d1b4d8d9b06cd62d9ad1c19b36335a6d1b60d6c5b358c31b36366c366c6cd8366c71b3635b036366c6b46cd8d9b06cd8cd69b1c1c0d9b1b387366c367381b3636c39b61b3606cd8d8d9b361b8dc0d9b1cc6e366c39c73806cd8d8b66c6c4d6c716d8e2366c6c5b363626d8cb6c710d9b1b1c6ce36386cd8d8cd9b1b11b36363366c6c70d9b1b16cd8d880
  decide +kernel

theorem part_lllrrrrrlrrllrrrlrllr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3339c7386cd8366c71b3386b4d68b5a6c60d9c6738e70d9b06cd8b666359ad16b4d688359ce39c366c1b35b0d9b0d9b1b46cd8db01b339c7386cd83671b361b363366c700d9b86d9b06cd8d98d9b1b306cd8db360d9b1cc9b363641adb0db360d9b1b36c1b36c0d6d1b66c1b3636743666b600
  decide +kernel

theorem part_lllrrrrrlrrllrrrlrll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllrrrrrlrrllrrrlrlll part_lllrrrrrlrrllrrrlrllr

theorem part_lllrrrrrlrrllrrrlrlrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d9b47386cd83738d8d9b03659ad8d9b0d9b0d9b06cb366d1b361b360356a6cd8d9b0e71ce0d9b1b361cd8e70366c6cd8738e706cd8d9b0e6c73803b361b361d9b0d9b06b66c39c6c35b361ce360766c6cd83b36366c0db8d8d9b06dc6c6cd803997331ccb9986d336c63699b6306b535a8d5a9ab5036cd8d9b06d9b1b3606cb366c6e1b360d96738d8d9b01ab539c6e1ce39c1b3639c6c1b36366c39b1ce0d9b1b361cd8e700766c366c3b1b360d6cd86e361ad9b0d9b03b36366c1d99b3606d9b1b360db36366c01b3336663999b330db19b631b6336c60d99b361b335a706cb66365b300
  decide +kernel

theorem part_lllrrrrrlrrllrrrlrlrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x76cd83d9c0ecd8d9b0766c6cd80ed9b0ecd839c6c738d86cd8e71b00ea747663670e9b381e3c3b34d9875b300e667331cccd99874ce98e99d8c1ad35a35a6ad40ecd8798799b360ed9c07b31b31b3371b0d6cd8074cd6ce1d983a67b30f601b33399b0d999b3383a674c7633b18366d1acd9b06b4d5b300
  decide +kernel

theorem part_lllrrrrrlrrllrrrlrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllrrrrrlrrllrrrlrlrl part_lllrrrrrlrrllrrrlrlrr

theorem part_lllrrrrrlrrllrrrlrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.l (by decide +kernel) part_lllrrrrrlrrllrrrlrll part_lllrrrrrlrrllrrrlrlr

theorem part_lllrrrrrlrrllrrrlrrll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b66c36730d9b1b360d99b361b4d9b072d9b0d99b303966cd8d9b06b399b3606ce3366c6cd836666cd8d9b00d9c6cd87661ae70e71b0d9b1ce360798d9b0d96ce0d6cd86e361ad9b0d9b00d9b1b1b3363706cd8cd9b186cd8d8d9b1ad0d9b19b363606cd8d8d9b1cc366c66ce30d9b1b1b3635a1b363366c6c03999d8d86cd8e3b1b3606ccec6c366c69b6366c06cd8b66c4d996c8d6c6c5b326ccb9c4369b61c6cd8c6cd8b66c46cd8da38d9b18d9b16cd880
  decide +kernel

theorem part_lllrrrrrlrrllrrrlrrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ccd9b0d6cd8399b361b366c0d99b361b366c1b3366c366cd80d999ce39c366c1b33366c6cd81b38cd9b1b361b360d9c66b636c366c035b361b361b8d8d9b073366c371b0e66cd86ccdc06b66c39c6c36cd86e360e66cd8738dc1ccd9b0e71b80366c6c6cd8d8738cd9b186ce3366c6c366c66cd8c1b3636366c6c3999b3630d99ad361ad3366c60366c6c6d8e1b36370db61e06cd8d8db478366c731b670db01b38d8b71b13656cc8db1c5b63626cae6439b1b19b4da31b638b66c46cd8d8b66c6c6366996cd880
  decide +kernel

theorem part_lllrrrrrlrrllrrrlrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllrrrrrlrrllrrrlrrll part_lllrrrrrlrrllrrrlrrlr

theorem part_lllrrrrrlrrllrrrlrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6e71b0ecd836669b366c1cb36cd80db2c6e58738d8e63671ce39c1ad9b00ecc746ce36ce0d6cd81e8ecc35b66c1b9c6c0366c6c6cd8d9b06cd8da366c6cd81b6336c6c3731b1b63606cd8d9b30d9b1ad1b36366c0e6673361cccd9a6c06cd9b0db360d9b1b26cd8d9b0366cd86d9b06cd8d935b1b360366cd86d9b06cd8da4d99b3581ad9b0db360d9b1b26cd8d9b003b319acdc6c3b3607a3c8db66c1b66c06ecc743a5ec3b301b36366c366c6cd8359b1b361acd8d66c0d9b1b361b366c36cd80d9c6c6ccd9b06cd8d8d9b1b3606d9b0d9b0d9c6cd86cd9b00d66cd86cd86cd8d9b1a1b36366c36cd8366c6cd8738dc073358d66cd0d9b1b361b36366c0d9b1b1b366c36cd800
  decide +kernel

theorem part_lllrrrrrlrrllrrrlrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_lllrrrrrlrrllrrrlrrl part_lllrrrrrlrrllrrrlrrr

theorem part_lllrrrrrlrrllrrrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_lllrrrrrlrrllrrrlrl part_lllrrrrrlrrllrrrlrr

theorem part_lllrrrrrlrrllrrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_lllrrrrrlrrllrrrll part_lllrrrrrlrrllrrrlr

theorem part_lllrrrrrlrrllrrrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b5af3361d90e99b2db30ee3603a7b2607a7c910fa675b360dd9a078ceb66c1ecd807b38790de8ec80fb31d0f9c6c3a0d680
  decide +kernel

theorem part_lllrrrrrlrrllrrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d998f530d634f9c6c1c7ce8d0e1cb91ad9c668d6cccd0e71ce1b386cd8d9b1ad8366cd80d738ce46b66721ce39c366c366c6cd8d9b06ce371b00ee38791ad35b360d96b66c07b383b30d6cce71ce06d9b36006b92ec99ae71ce0dce360771b0e8dccd9b06e71ce01ece18d79c7383b200f4c7a46c69e9d18e3d3a318d68e719b26ccd91ce39c366c371b1b36366c1b3639b47380738cd93666c8e787386cd873a39c399ce1b360d9b1b4db0e9d006ce71b1b26cd8d9b1b360d99b8d80d9ce3634d9b1b36366c1b339c6c00e5a679c6c3c36ce39c6c1b9c7380f38d8786d9b473a39c0dce39c0399d6cd83ce36072eb66c1e71ce000
  decide +kernel

theorem part_lllrrrrrlrrllrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lllrrrrrlrrllrrrrl part_lllrrrrrlrrllrrrrr

theorem part_lllrrrrrlrrllrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lllrrrrrlrrllrrrl part_lllrrrrrlrrllrrrr

theorem part_lllrrrrrlrrllrr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lllrrrrrlrrllrrl part_lllrrrrrlrrllrrr

theorem part_lllrrrrrlrrllr : start.l.l.l.r.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lllrrrrrlrrllrl part_lllrrrrrlrrllrr

theorem part_lllrrrrrlrrll : start.l.l.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lllrrrrrlrrlll part_lllrrrrrlrrllr

theorem part_lllrrrrrlrrlrlllllll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x738d9b0d8
  decide +kernel

theorem part_lllrrrrrlrrlrllllllrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b62db132e5b625366d36871b4da369b436c1cbb11d68bad126cda6d0e369ad1b4da1b60e5c8e5c90dab50d9ad1c6b4d9b0e1ae4726b5a8cd59b35870f2346d368d9b60d9b0d9b61b3706cd836c5b35a30e71ce870da6b46d8dac1b61b4da36c6d8366c1b62d9ad1872f0c1b35a56e4a0
  decide +kernel

theorem part_lllrrrrrlrrlrllllllrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c3671b360d9b1ce0d9ce1b33661b3639c0da6cd1b636c1b39c1b358d9b60da7380e6d873a1b0d9b1ad8d86cd8d9b06cda366c1b363663671b360d9b1b3606ccd598d9b1b360d9ad0d99b31b36366c1ad366c078f0d839e1ce1ce39c1ce39c39c7381b8db0d99b3839c738366c6cd98738e701b39a35a6b435b1ad35a0dad1b35a1b635ad01d8ec3c760e71ce0e78738738e7036c6cd61b36366c1b3639c1b6366c3666cd839b1ce035ac6b4d686d8d69ad06d68dad0e9b5a00d9c66ce31cb6474b6c4c6cd8cd9b18e5d2397247333998d96c8d9b471b4d8e1cb6c4366c66cd8c738ce7186cd68cd9ad1c397480
  decide +kernel

theorem part_lllrrrrrlrrlrllllllrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd9a366cd0d9ad86cd9b0366c7360d9b1b3586cd8d9b41b3639b035a6b46e4d721b61b4d68db1ad60d9b03a9b5a1cdad06c35a6b46b1ad35a361b366c366cd81b34d9b41b336359ad1b0d9ad86cd9b0366d1b3681ab53669ab43a35a72d1b358d9b06d81ceb439c360ec75b0763b0738e70763b0e760e71ce06d8db30d9b1b360d9ce0db1b61b36366c1ce39c06ad365b235a9ad0d9b361ad35a0d69ab51b5a1ab5a366b40766b0dacd60eb61d9ac0e71ce0ed1d6c1d8ed0738e70366cc6cd986cd9ac366b4da06b39c1ad9c366ce0d9b1b366c0d9b1ce035a6cb51ad365a86cd9a35a6b41b568ec36b46d68036c5b38c71b926d8b6c4ce47333998e5b236c5b3631b90d9b19b3631cb711b62d6c4e80
  decide +kernel

theorem part_lllrrrrrlrrlrllllllrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lllrrrrrlrrlrllllllrrl part_lllrrrrrlrrlrllllllrrr

theorem part_lllrrrrrlrrlrllllllr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lllrrrrrlrrlrllllllrl part_lllrrrrrlrrlrllllllrr

theorem part_lllrrrrrlrrlrllllll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l (by decide +kernel) part_lllrrrrrlrrlrlllllll part_lllrrrrrlrrlrllllllr

theorem part_lllrrrrrlrrlrlllllrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x74e8d9b0d8
  decide +kernel

theorem part_lllrrrrrlrrlrlllllrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b62d9b18ce4db16cd899a369ce1b8738e70dc1cb6c46b5a336b470e1ad366c3a366c6cd86d8396d88dad16d68e18366ad4367361c734e6c36c1ae46c9b366d0e35a6cd86d835c8d91ce39c39c39c73873835b16cd8e0db1d1d8db072c366c7361b361b3639b0d9b06d8b66c707638e6d83606acda56b4b40
  decide +kernel

theorem part_lllrrrrrlrrlrlllllrrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0e71ce0d9b1b361ce370366c6cd86cd86cd8d9b0dc6c0db1b35a1d8d6b41cec3d0366e1b3661ce39c1b36366cc39c7381b8da366e0d9ce0d9b1b361ce39c074dad0e6d60f1e039c7386e361ce39c366c1cd8e70d9b0e6c7386cd81ccdc35a6b4366c6b4da0d69ad1ad35a1b36366b40738e70e71ce0e71ce1ce370366c6cd8738dc1b36366c39c6e0367386b4d686cd8d69ad06b4d68d9ad0d6c6cd680365b26b46d8b66c4e86cb64e5b236c5ad89c1ab535a366c71b36361cb6c4365b26ad46cd8e366c6c396d880
  decide +kernel

theorem part_lllrrrrrlrrlrlllllrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b636c366d839c738366e1b361ce39c0da6d1b3686d86cda366c366c0d5ad1acd686d8d9ad074e39d036c6d686d8d9b073639c1b636c371b360e71ce06d368db1b60db0da6d1b636c1b3606d68d6b436c6d68397380e71ce1b8d8738e70dc6c1b3639b0d9b0d9b1cd86cd81ad35a35a6b4366c6cd86b4d6835a6b646cd686b4d68d66b4078ec39e0e71ce0e71ce1ce39c0da6d86cda1b3706cdb0d9b0e71b80d5a9cb646b4d686b366c35a6b41ad356a366b435a6b46cd680365b26d1cb6926cb64e8e5c91ab535a35b16cd8c6e4365b26ad46b62d9b18dc80
  decide +kernel

theorem part_lllrrrrrlrrlrlllllrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lllrrrrrlrrlrlllllrrrl part_lllrrrrrlrrlrlllllrrrr

theorem part_lllrrrrrlrrlrlllllrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_lllrrrrrlrrlrlllllrrl part_lllrrrrrlrrlrlllllrrr

theorem part_lllrrrrrlrrlrlllllr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lllrrrrrlrrlrlllllrl part_lllrrrrrlrrlrlllllrr

theorem part_lllrrrrrlrrlrlllll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lllrrrrrlrrlrllllll part_lllrrrrrlrrlrlllllr

theorem part_lllrrrrrlrrlrllllrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d5a8b55cae51c32e5d5a894e999d2c6cd8d699b06d86ccd99366c6b34366cd0762d6ad461b272b94d699a6b4cd0db0d996cc9acda335a6d186cd683a5b56a23643792ba50d5a9acb591b61b2d4d96c8d9ad072ead4466ab65a8e35a6cb646d60f231b33593669b30d69b360d96c9ccd986cd8d9b0356a6b351c6ad4d66c8db036636716ce26b63366c61ad366c1b2d93666d30d9a6cd81aad5a8e356a6cb591b606cc1d2b94da5b62669cb6c4c83aa5b9762579288d4
  decide +kernel

theorem part_lllrrrrrlrrlrllllrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ab366b0e356a6cd61b60e5d234d6ad471ab5365b236c1e468db1b61b636c1b361b4da366d8367381b35a3359b4da1c1e3c386cd3668db1b360d9b43669b31b6366c1b39b035b16cda6c383660d59cb92d35c9435b26cd61b361ad3668d9ce06d8b59ad1c1a6cb64d96c8d6b0e5b26b646b35a0ec5ad6a38346cd8d9b0e71ce0d9b1b361ce39c0d69b361b61ad366c366c0f19b0d66cc6e366c1b3639b06cd8d9b0e6c73606b5366c36c35a9b361ad81b341ae4adc94d96c9d1b926cb9938e40db92ba5172b536c5ad89972db128e0dc4
  decide +kernel

theorem part_lllrrrrrlrrlrllllr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lllrrrrrlrrlrllllrl part_lllrrrrrlrrlrllllrr

theorem part_lllrrrrrlrrlrllll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lllrrrrrlrrlrlllll part_lllrrrrrlrrlrllllr

theorem part_lllrrrrrlrrlrlllrllllll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b359b0
  decide +kernel

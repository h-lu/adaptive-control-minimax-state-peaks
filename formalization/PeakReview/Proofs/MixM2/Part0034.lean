module

public import PeakReview.Proofs.MixM2.Part0033

/-! Mixed root 2, leaves 598992 through 616631 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlllrllrrrlllrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce339c63670da71b239c6738c726cb0daad686ead06e1b89b656ca68db362cd8363646b439c6cce586d36361e3c35a8d9c1b356c93721ecad43d96c9839c39c4daad61bab41ce1b88d95a0
  decide +kernel

theorem part_llrlrlrlllrllrrrlllrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x76366cd9ac0dcecd80f6ce706db807dce0db9c01dd87833ab64d879b31b4079c7b0e0f760ec0f93391ead1836b361b969b06cd681e773a06ed80f6e706ec03b39c3b0e71ce1b607761cec1e3607663b3603ec38ecd8707d871d9b0e075a3ccd06d8dac3603b1d9ad0d9b34d9b01e367366c07f3836e700fe71ce00fb1ce346cd9a0f4e718f1b8d00f38791e98f307666cb1b2d435ce8d8d968d96ca0d9ac6cd680f6e706ee01f73836e7007761e0f8e0ecb64d8766cc6d01e71ec383dd83b03e4ce987b2e460dacd86e5a9b06d35a00
  decide +kernel

theorem part_llrlrlrlllrllrrrlllr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrlrlllrllrrrlllrl part_llrlrlrlllrllrrrlllrr

theorem part_llrlrlrlllrllrrrlll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlrlrlllrllrrrllll part_llrlrlrlllrllrrrlllr

theorem part_llrlrlrlllrllrrrllrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce9c35b0ed94da8761dac9b5a43872d0d7274772d26e50eb43a4374786d3873b2374399a9b41b2d4d999ac8762b533b19a78a6a8d5b22738d8e71cc3656cb0d96ac991acce59a68ad96c9473b30dd90d99b1b350e7a71a1cecc1b38d99ac0d6c66ac9b33543b19a763346ad4763b0d8d9395a86cb591d2371c6ce1bc8dc369b06cb536666c878ad33b19a78a6a8d5b223666a6b1ac6ccd4d99ca35a1d1a6ccd668a0d9b15a6cad46ab95690
  decide +kernel

theorem part_llrlrlrlllrllrrrllrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8ed8dc1e66c78e3980ec6e8d74366cd366c03f05de58e738c1bcb601d9ccd8d5a39c6c6cb41b3b1b1ccd8d5a06cd5a399ab501fce0ee700fe700fb1ce31cd983ce718e6e300f385e631b666ca6cb90d738d8d968d96c8366b1b35803d9c3e3c3b1c3c79c01d8ed8d8799b1cce601f8c793c798d839b9cc0ec6a9d8e81cbce1ec0d9ce363568e746c6cb41b3b1b1ccd8d9681b3568d9ab400d9b1b387b2d23d9439c39c47d49d1d21b34db0d9a6b360d6c9ad18d6a6ad46ab65a235a6cd169b2c3671ccd8e71b06b4da346b4da3669b34365a9ad9186d8d8e8d6936b1680
  decide +kernel

theorem part_llrlrlrlllrllrrrllr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlllrllrrrllrl part_llrlrlrlllrllrrrllrr

theorem part_llrlrlrlllrllrrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlllrllrrrlll part_llrlrlrlllrllrrrllr

theorem part_llrlrlrlllrllrrrlrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b636c399ce1ce35b03b1ad86d98db236636cc6d986e93606cd8d9b0d96cd039d1ae70d9ce074ec399b1b938d839ad1d40d9e706cf381cda399a733606b6366c356cd0d669cb4d3611aec36798366ad90e6d1b1ab64835b1b398738d9b0e71b3981cd8db0db8c6d986d6c637486e718db30e5b3631b5a40d9b1cd986d34d8d9b46c074db0e66d1ccdb03b1ad86d98f236636cc6d91b9306b6366c365b3406ce6738738e70369b61ce363c71cc0d9b1cd86cd8d9ac1b3394d68d63666ca6ccd472b43aa0d9b39c367381ce3669ccd81b4d6c356cd0d669b4d361035b1b361ab6472729ada3331ab662b65346ce6366ce0d5acc365b24d5b345a35b1b361c6ad49ca3669b361c69ad629d4ac0
  decide +kernel

theorem part_llrlrlrlllrllrrrlrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x76336cd9b41f380f38761cdc6ce636740dce6c03b98d7381adc36738359a9b34d907a760f31b9c1ab660738e669b38d0dc6cb6686d48e71b34d9a1b33998e41cd9e38733c780d9ce1cce70733635939a731b34d03b98d7381ae70d738359a9b34d90369ad86cd8d6366c6d074e399b1ccd83666cd1b50738e669b3634371b2d9a1b480
  decide +kernel

theorem part_llrlrlrlllrllrrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlrlllrllrrrlrll part_llrlrlrlllrllrrrlrlr

theorem part_llrlrlrlllrllrrrlrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b66c373839c6738c35a69b34d586359a9ccd686b46366c6cd987334e7186ad649ab6628d69ad1b3986c6c9b36359ac3346cb64aea50dcc66cd4d9a1ce2d9361d3a38d696cd246cd9b0d9cce60d69a6cd35839c5b270e6a6b5a19aad6921b4e8d8d69a733986d0d96c8e66738c56cb64a0
  decide +kernel

theorem part_llrlrlrlllrllrrrlrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6f0f0e6c79c1d8f380d6e718db3630d96e8de0c6cb99cc60dcc9b9c46dc6e1365ba378301d8cd9b1ce1cd8dc03673873c7073c37383671b9c0763b0db3631b9b861b2d9cc6365b36306d9c636cd8c365cce631b2d9b180db361d9b06cda398d9b1ce00f8ec36cc6d983c758db301db1b61b63686d8db0da6d806ba4e7473b066cb56c91e39c336586ce98cd9ad14d9b19b4a1cec370cdb2e6688e71ce19b2d5a90ec676319b638a6ce63366d141b34d4d9b1ad01bc71e63878e36cc76039c6d8f0e9c36c6d86d380ec7c1b35a374c1b33653666ca36c6729b28e7866cb1b33651b3633653699ca0d696b480
  decide +kernel

theorem part_llrlrlrlllrllrrrlrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7339c39e383c786e706e3c37380eb1d86d9b18db3630d96ce631b2d9b1836ce31b66c61b2e67318d96cd8c06b66c3b360d9b1cc73639c0366c6ce61ce366c3c71b3981cd8db0dce31b661cb5b18db486d9b18dce30d96cd8c6b5b1039cc736706cd36366c6c0378e36cc70ec786d98db301ce36c761b4e1b636c369d01da3e0d9ad1b983719b29b33651ad8ce53651b39d0cd963719b28d9b19ad29ad33941ab52d5a9073399ce1ce39c0d6c6d8738d8f1c73039b1cd86cd8d9ac1b3365365a8d63666ca6ccd946cad0ea80
  decide +kernel

theorem part_llrlrlrlllrllrrrlrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlllrllrrrlrrlrl part_llrlrlrlllrllrrrlrrlrr

theorem part_llrlrlrlllrllrrrlrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrlrlllrllrrrlrrll part_llrlrlrlllrllrrrlrrlr

theorem part_llrlrlrlllrllrrrlrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e70f383b399ce1e3cc0739c6cd8d9b00f386f3c3c1b39c73c00d738dc783cc78dc0738d9c3c71b360e69cd1ccd8c6cd39a39981cd9e38733c780d9e387339c1ccd8d64e69cc6cd301b8d8e6731d873398f3039738e63c71cc1b36365b20d6c6b61b38da399b1b41b4e399b1ccd83669acd1d407c6e1cf03d878d878f0762e71b1ce3036738dc783d1c78dc0738d9c3c71b360e69cd1ccd8e1ce2e66c035f31ce1e8e079c731d8e706cd34d9b1b01b8d8e66c6d8763cc0e5ce398f1c7306cd8d96b200
  decide +kernel

theorem part_llrlrlrlllrllrrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrlrlllrllrrrlrrl part_llrlrlrlllrllrrrlrrr

theorem part_llrlrlrlllrllrrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrlrlllrllrrrlrl part_llrlrlrlllrllrrrlrr

theorem part_llrlrlrlllrllrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlrlllrllrrrll part_llrlrlrlllrllrrrlr

theorem part_llrlrlrlllrllrrrrlll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce364d8e6c65ca8d9b1b2738d91b63934d9b1a4365b2574a69b33668ccd5a94d50daa4
  decide +kernel

theorem part_llrlrlrlllrllrrrrllr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1bd683759b303cece0dcc1e766c1bb8079c7386cc738e70e711b0f38e70e6c39c738738c3607b8786763343e71b0e3b31d03ab475a836c6d86c1dc783b98f03d38d8e4d99c8d1e71ce1b89ce36364683cce61f19cc1b4db06ea3036ce6cd81f5a079d9ce81cecd80f3b3b1d80e7673a00ece70ec39c7386d81d9d8ec1ce607668ecd80f6c38ecd8707b61c766c381d68f2d06d8db30d83bb8370776c1bc079c7386cc738e70e711b0f38e70e6c39c738738c3607b1c678cd0f9c6c38ecc740ead1d6a0db1b61b00d9b1ccc66a6b35a2d1d5a4db2b948e393a9d6458d8738ce718e4d96366c73319a8db2d92d1b656c1b1b2795a4db2b948e391ac0
  decide +kernel

theorem part_llrlrlrlllrllrrrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlrlllrllrrrrlll part_llrlrlrlllrllrrrrllr

theorem part_llrlrlrlllrllrrrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6e369ad0e784d9b1b23cd6869a76348e9c6d8d878e386e39b43a7618766ac6cd5a838d3cda1a6839c6c738d86ad91ad4a6cd399a3346d4ad4738d8db1c74c365ac8d65ab25399b1ce361ad47528d96c95b528395a5b2b9498
  decide +kernel

theorem part_llrlrlrlllrllrrrrlrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ccd98d9b0d6b466d48dc66e31c9b2d0f5a1ead06c6c9b65b258db2b4363646b43671b3a1b356c86d3636365b246e3366366c36c71b487b2b50f671439c39c4dab586ead06e1b88d95a0
  decide +kernel

theorem part_llrlrlrlllrllrrrrlrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7636e1b359b340f1b39b3603bb3b1d80e76763b007dce0db3b1d801f2742ed9361db26d01e71e8e0f6383d3391ec9836b361b9726c1b35a079d9ce81e3b3603cecec76039d9ce803ce39c3b0e71ce1b360d9875ce1ce39c1b66c1b3603cec38f31d8707b61c766c381d5a8f2d06d8db30d80ee1ae8d9d8366cd8d9b01d8d9b359ad01fce1b9c03f9c03ec738c73660dce718e6cc03cc5e626b666c9b2e436738d8dc6365b20d9ac6cd603db39c1b673a01f73836cec76007ce1d82eb64d876cc6d01e71ec383dc383d3391eb460dacd86e5a6c1b35a00
  decide +kernel

theorem part_llrlrlrlllrllrrrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrlrlllrllrrrrlrrl part_llrlrlrlllrllrrrrlrrr

theorem part_llrlrlrlllrllrrrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlrlllrllrrrrlrl part_llrlrlrlllrllrrrrlrr

theorem part_llrlrlrlllrllrrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlllrllrrrrll part_llrlrlrlllrllrrrrlr

theorem part_llrlrlrlllrllrrrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1af9c1f03c5f383e700f874ec3686f187356cc3666cc63b1b521e9e60ec6d86ad9a0f1d3b0d839c6cd36686cce66391d5ac3666cc40dc6d8d7307334e71ad0d91e74359b31a1ba35d8366d436d175239c726ca1d3a367386ce703a761ccd8db271b074d6c36a0d9d8d7306e365b3436436761b3cc1b8d96cc1b4d6c36365b246e8dd0d9d0dc5d481ad4ae5355a366d1c59b2a6cab540
  decide +kernel

theorem part_llrlrlrlllrllrrrrrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd364d96c8e4e5359a9ad3516356cd156ca8d9b1b367073339c46ad649ab6629ad8d9b0d96c8e4e51b36359ac33a935356cd150
  decide +kernel

theorem part_llrlrlrlllrllrrrrrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad8d6c39c738738e7037646e86cda61bce237643672d693606cd8d9b0d96cd03a6d86ce70e67381b38d9b0dc71b360e9ad86ad90399b9c1e337381b4d6c399b1ce3606cd8d9b0d5b30d9669a6cb94e53611b3b0d9e60dc6cb66835b1ad86c6cb5920d9cc6ce7078e3670f1e1b8d81cd8dcc36cd8c6e7186cb66c636b486d9b18dcd8c365b3631b2d6c6036cc6d9b06cd3639b1b01b635b0e6738738e703b1b361b6636c8da636e31b661b693606cd8d9b0d96cd01e3c35ce0f1e1bb1c0d6c6d8738d8ec71cc0e6c7361b34d9ac1b3365365ca3563666ca6cd8d946d2b43aa83679c1e337381b4db0e66c733606cd8d9b0d5b34395a69b2e534d840
  decide +kernel

theorem part_llrlrlrlllrllrrrrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrlrlllrllrrrrrrll part_llrlrlrlllrllrrrrrrlr

theorem part_llrlrlrlllrllrrrrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1dc3c3c6cd69ad81b9ce03ce1d8739c6cd8d9cc0f1b369ad00db635cc1b398d9ce0d66c9b34d907a760db1b61b3366a07368e66b4738d439c6c738d686d48e71b34d9ac1b33998e41b3678e1ccf1e03678e1ccf1e0733635939a731b34c0ee635ce06b636730d66a6cd3640d6c6cd86ce368e671b606ce366c36c6d83669ab61d41cda399a738d439c6c738d686d480
  decide +kernel

theorem part_llrlrlrlllrllrrrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrlrlllrllrrrrrrl part_llrlrlrlllrllrrrrrrr

theorem part_llrlrlrlllrllrrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlrlllrllrrrrrl part_llrlrlrlllrllrrrrrr

theorem part_llrlrlrlllrllrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrlrlllrllrrrrl part_llrlrlrlllrllrrrrr

theorem part_llrlrlrlllrllrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrlrlllrllrrrl part_llrlrlrlllrllrrrr

theorem part_llrlrlrlllrllrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r (by decide +kernel) part_llrlrlrlllrllrrl part_llrlrlrlllrllrrr

theorem part_llrlrlrlllrllr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrlrlllrllrl part_llrlrlrlllrllrr

theorem part_llrlrlrlllrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrlrlrlllrlll part_llrlrlrlllrllr

theorem part_llrlrlrlllrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1be2dc706d8dc36da61b83566b4d40dcbc4e983f30778786dcd6c0de036d9cc6b606dcc1d2ed1ce371c366a0db5b1ac06cd6c535a3d1ad89b335b0b46cd69406dc71b7237072d9c356cc03e45c9b1ad4d99ad0b39479c3ce0da8dd44f9172366c6cd1ce4d8f1726c1c6d49ad359ac2c0dab4dd25a899ba49ba5ab5a266d26b58b99a6cd3918d35ab5898750d36ab65a261d0
  decide +kernel

theorem part_llrlrlrlllrlrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cad2dd45729ca8
  decide +kernel

theorem part_llrlrlrlllrlrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7636c6d16d8da36c6d8371b86e3703671b346cd81b4e2d9a6d31b8e371a1b50738e70d9ce0b6c6d86e98dc86e370dc6e06ccd9366c0d5ad16cb53666c886ccb71b86e3706e370dc6e06cd8c356e3c371c3c786e3c0d69835b1b45b8dc371b8371b86e370366c61b4e2dc69b31b8d8dc686c06d93365a4f51b269b2d64c0db92d4dab5a269b9223d687334e71cc2de31b46cd1bb23743791b06ab5a0dad588d9ac5ccd3669cc31a39c7386ce705b8dc37646e8371b86e3703669c1ab5a2d96a6ccd911b34e71b0b791b1b346ec8dc3791b06ac375483569b2d2d41b56ad10
  decide +kernel

theorem part_llrlrlrlllrlrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b99b1ce3985bb18da36c6c374c6e46f18da0d5a6cb506b56ad11acd9a2d9a726d8d3668750d8738e70d9ce0b6c6d86e98dc86d8db0db1b606ccd93669b30356b45b2d4da66c88e66c738e616f18da369a374c6e46f18da0d5a6cb506b56ad106ad365a836ad5a236b4b5a72d134dd24d66cd173393669cc3a1b1d2d66b44c3a868
  decide +kernel

theorem part_llrlrlrlllrlrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlllrlrrlrl part_llrlrlrlllrlrrlrr

theorem part_llrlrlrlllrlrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlrlllrlrrll part_llrlrlrlllrlrrlr

theorem part_llrlrlrlllrlrrrllll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7743a7613c723b1ae61c6ad626e8b90eb6366b0798ece0e1dd0e9d847336639c6cd8356b34359a9b34d644ec6b61c6b58836a8d59a6d52b535584
  decide +kernel

theorem part_llrlrlrlllrlrrrlllr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e66cd1b36366c0ecd8766c1ad50eb6366b0798ece0e0e71ce6361ec38ec6cd1ce606b4d4d69a6ac86d36365693c9a6d1b2cd948d1ccd9c39c6cd8356b30d66a6cd35910ecd8e726c371b1cd39a0771b0ee37035a6a9b34b95a41d99b346cd8d9b03b361d9b06b5581bce0dd83cc6cc7636683e706f381cd8f31b30365a9cb46b4a6cb4b5439a69ce4d1b2d93589b334d9a9a366691b5239c7398d86ec38ec6cd1ce606b4d4e5a69ab21b4d8d95a4e7269b46cb4d948d03569a9b4ab54d5a0d9aa6cd5a859b529b4ab51b35a4db1ad2336935a6a9b34d6916355ad159b4a84
  decide +kernel

theorem part_llrlrlrlllrlrrrlll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrlrlllrlrrrllll part_llrlrlrlllrlrrrlllr

theorem part_llrlrlrlllrlrrrllr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x77b1d81bba03be63b36037b1d600da69b52b51cb64da359a9b34d685a6d4b03ccd87b19e306d50fc3877741bc06b353669ab41d68ecd08
  decide +kernel

theorem part_llrlrlrlllrlrrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlllrlrrrlll part_llrlrlrlllrlrrrllr

theorem part_llrlrlrlllrlrrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1f870eee83e035a6a6b4d5a0eb476684f3879c1b5474ea23ba1d8ec278dd11ad8d9cc38d5acc4dd1721d6c6cd60f31e7070ee874ec2399b38738d9b06ad661ad353669ab226d8d730e356cc41b546accda56a6a89b363668f1e26c6e8b9360cda90
  decide +kernel

theorem part_llrlrlrlllrlrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlrlllrlrrrll part_llrlrlrlllrlrrrlr

theorem part_llrlrlrlllrlrrrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7cc79c0ee6cd9c6e360373b3980f1da35b1ce370e6c73806e73671b8d801cce70bcce61ce370e7873839a731cb90369768d9c6e361b363580e71e1d86e71ce0e787387370e781cb9371073398bb398738dc39e1cf035a73203cce707339c26e3639c6e0d5ac8d5cc91d6c35cc4d9c6cd86721db1b1b36839c73a1b439c738734e706cd369b09ce2e7123b34d9b0738e709b8d8e71b835ac4d5cc900
  decide +kernel

theorem part_llrlrlrlllrlrrrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7bc6ce6e1cf07370e6e00de366e370de1b8039b7a39b0e6e0e731e39806ee1b39b873c1cdc39b8003ce39e07ce3c70365cdb0e6d839b8736c0f1b1b8d87336603e71ce0738f0e39b61b70736c39b6073639b0d99cc03f1e1e06ae6c7370770e6e073398c1f38f1c0d9a736c39b60e6e1cdc0d99b31a03ce39c39c7381cd8e6c39b1cd839c73178e39c21ce3969cce435a5d26d50771b1ce37036c6e1cd8db07334b99cc4366d1ab5a1b34b5b121e71ce1ce39c0e6c7361cd8f1b078e3c70f1c239c73398e71cc1cacd69a43ce39c39c7381cd8e6c39b1cd839c731b8e39c11b4da3969cce435b16b49b5200
  decide +kernel

theorem part_llrlrlrlllrlrrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlllrlrrrrll part_llrlrlrlllrlrrrrlr
